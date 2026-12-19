import LongTails.Proofs.TimedLocalWeights
import LongTails.Proofs.TimedLocalSampling

open MeasureTheory LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedLocal

noncomputable section

variable {p : Params} {f : Point p → ℝ} {g : Point p → p.Ω → Point p} {r : Point p}
  {μ : Measure p.Ω} {q : ℝ} {K : ℕ}

lemma gap_pos (h : Model p f g μ r) (z : Point p) : 0 ≤ f z - f r :=
  sub_nonneg.mpr (h.minimum (Set.mem_univ z))

lemma oracle_meas (h : Model p f g μ r) (x : Point p) : Measurable (g x) :=
  h.measurable.comp (measurable_const.prodMk measurable_id)

lemma loss_meas (h : Model p f g μ r) : Measurable f :=
  (continuous_iff_continuousAt.mpr (fun y => (h.grad y).continuousAt)).measurable

def noise (p : Params) (g : Point p → p.Ω → Point p) (f : Point p → ℝ) (x : Point p) (ω : p.Ω) :=
  g x ω - gradient f x

lemma noise_mem [IsProbabilityMeasure μ] (h : Model p f g μ r) (x : Point p) :
    MemLp (noise p g f x) 2 μ :=
  (memLp_two_iff_integrable_sq_norm
    ((h.integrable x).sub (integrable_const _)).aestronglyMeasurable).mpr (h.second x)

lemma noise_zero [IsProbabilityMeasure μ] (h : Model p f g μ r) (x : Point p) :
    (∫ ω, noise p g f x ω ∂μ) = 0 := by
  unfold noise
  rw [integral_sub (h.integrable x) (integrable_const _), h.unbiased]
  simp

def credit (p : Params) (q : ℝ) (K t i : ℕ) (f : Point p → ℝ)
    (r z v : Point p) (s : Value p) :=
  2 * (scale q t * mass K i) * (f (mix t z s.2) - f r) +
    ‖s.1 - r‖^2 + mass K i * ‖s.2 - r‖^2 +
    reserve K i * (mass K i*‖s.2 - v‖^2)

lemma credit_pos (h : Model p f g μ r) (hp : Tuning p K q) (t i : ℕ) (hi : i ≤ K)
    (z v : Point p) (s : Value p) : 0 ≤ credit p q K t i f r z v s := by
  have := gap_pos h (mix t z s.2)
  have := reserve_nn hp.steps hi
  have := hp.pos
  unfold credit scale mass height
  positivity

def allowance (p : Params) (q : ℝ) (t : ℕ) (f : Point p → ℝ)
    (r z v b d : Point p) :=
  2*anchor q t*(f z - f r) + ‖v-r‖^2 + 4*speed q t ^ 2 * ‖b‖^2 -
    2*speed q t * ⟪b, v-r⟫ + 4*speed q t*p.D*‖d‖ + 8*speed q t^2*tolerance p^2

def advance (p : Params) (g : Point p → p.Ω → Point p) (q : ℝ) (K t i : ℕ)
    (z v c a : Point p) (s : Value p) (ω : p.Ω) :=
  move p.D q K t i v s (g (point K t i z s) ω - g c ω + a)

lemma mean_step [IsProbabilityMeasure μ] (h : Model p f g μ r) (hp : Tuning p K q)
    (t : ℕ) {i : ℕ} (hi : i < K) (z v c b d : Point p)
    (hc : p.S^2 * ‖mix t z v - c‖^2 ≤ tolerance p ^ 2) (s : Value p) :
    let F := fun ω => credit p q K t (i+1) f r z v
      (advance p g q K t i z v c (gradient f c + b + d) s ω)
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ credit p q K t i f r z v s +
      weight K i * allowance p q t f r z v b d := by
  intro F
  let x := point K t i z s
  let e := fun ω => noise p g f x ω - noise p g f c ω
  let l := weight K i
  let A := speed q t
  have hm : Measurable F := by
    have hx := oracle_meas h (point K t i z s)
    have hz := oracle_meas h c
    have hf := loss_meas h
    have hy := OracleTemplate.measurable_clip (E := Point p) p.D
    unfold F credit advance move
    dsimp only
    unfold mean mix
    fun_prop
  have he (ω : p.Ω) : g x ω - g c ω + (gradient f c + b + d) =
      gradient f x + (e ω + b) + d := by unfold e noise; abel
  have he' := (noise_mem h x).sub (noise_mem h c)
  have hz : (∫ ω, e ω ∂μ) = 0 := by
    unfold e
    rw [integral_sub ((noise_mem h x).integrable (by norm_num))
      ((noise_mem h c).integrable (by norm_num)), noise_zero h, noise_zero h, sub_zero]
  have hpq := hp.pos
  have hl := weight_pos hp.steps i
  have hA : 0 < speed q t := by unfold speed height; positivity
  let V := p.S^2 * ‖x-c‖^2
  let C := credit p q K t i f r z v s + l * allowance p q t f r z v b d
  have hb := centered_bound (μ := μ) (g := e) (C := C - 4*(l*A)^2*V)
    (v := (-2*(l*A)) • (s.1-r)) hm
    (fun _ => credit_pos h hp t (i+1) hi z v _)
    (he'.integrable (by norm_num)) hz
    ((memLp_two_iff_integrable_sq_norm he'.aestronglyMeasurable).mp he')
    (show 0 ≤ 4*(l*A)^2 by positivity) (h.variation x c) (fun ω => by
      let y := OracleTemplate.clip p.D ((1+l)⁻¹ •
        (s.1 + l • v - (l*A) • (gradient f x + (e ω + b) + d)))
      have hy := energy h.convex h.grad h.smooth
        (show 0 ≤ scale q t * mass K i by unfold scale height mass; positivity)
        hl.le hA.le (show 0 ≤ weight K i * anchor q t by unfold anchor height; positivity)
        (next_pos hp t i) (scale_split q t K i) (smooth_step hp t i)
        (mix t z s.2) z s.1 y r x (mix t z (mean K i s.2 y)) v (e ω) b d
        (mix_eq hp.steps q t i z s.2 s.1) (mix_eq hp.steps q t i z s.2 y) h.radius rfl
      have hd := drift hp t hi z v s.2 s.1 y c hc
      have hn := mean_norm hp.steps i s.2 y r
      unfold F advance
      rw [he, real_inner_smul_left, real_inner_comm (e ω)]
      change credit p q K t (i+1) f r z v (y, mean K i s.2 y) ≤ _
      unfold C V credit allowance l A x point
      dsimp only
      linarith only [hy,hd,hn])
  exact ⟨hb.1,hb.2.trans (by change C - 4*(l*A)^2*V + 4*(l*A)^2*V ≤ C; linarith)⟩

end

end LongTails.Proofs.TimedLocal
