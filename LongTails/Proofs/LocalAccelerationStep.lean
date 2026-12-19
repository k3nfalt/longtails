import LongTails.Proofs.LocalAccelerationMoments

open MeasureTheory LongTails.Algorithms.LocalAcceleration
open LongTails.Setups.IntermittentPairedGradients
open scoped RealInnerProductSpace

namespace LongTails.Proofs.LocalAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma combine_norm {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 < a+b)
    (x y r : E) :
    (a+b)*‖(a+b)⁻¹ • (a • x + b • y) - r‖^2 ≤ a*‖x - r‖^2 + b*‖y - r‖^2 := by
  let w := (a+b)⁻¹ • (a • x + b • y)
  have he : (a+b) • (w-r) = a • (x-r) + b • (y-r) := by
    unfold w
    rw [smul_sub, smul_inv_smul₀ hp.ne']
    module
  have hh := congrArg (fun t => ‖t‖^2) he
  simp only [norm_add_sq_real, real_inner_smul_left, inner_smul_right, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs] at hh
  have hs := mul_nonneg (mul_nonneg ha hb) (sq_nonneg ‖(x-r)-(y-r)‖)
  rw [norm_sub_sq_real] at hs
  apply le_of_mul_le_mul_left _ hp
  change (a+b)*((a+b)*‖w-r‖^2) ≤ _
  linarith only [hh, hs]

noncomputable def energy (q : ℝ) (K t i : ℕ) (f : E → ℝ) (r : E) (s : E × E × E) :=
  2 * (scale q t * mass K i) * (f s.1 - f r) +
    ‖s.2.1 - r‖^2 + mass K i * ‖s.2.2 - r‖^2

variable {p : Params} {f : p.E → ℝ} {g : p.E → p.Ω → p.E} {r : p.E}
  {μ : Measure p.Ω} {q : ℝ}

lemma energy_pos (h : Model p f g μ r) (hq : 0 < q) (t i : ℕ) (s : p.E × p.E × p.E) :
    0 ≤ energy q p.K t i f r s := by
  have := gap_pos h s.1
  unfold energy scale mass height
  positivity

lemma mix_eq (hp : Tuning p q) (t i : ℕ) (z w u : p.E) :
    (scale q t * mass p.K (i+1)) • mix q p.K t i z w u =
    (scale q t * mass p.K i) • w + (weight p.K i * anchor q t) • z +
      (weight p.K i * speed q t) • u :=
  smul_inv_smul₀ (next_pos hp t i).ne' _

lemma raw_step (h : Model p f g μ r) (hp : Tuning p q) (t i : ℕ)
    (z v : p.E) (s : p.E × p.E × p.E) (e b : p.E) :
    let x := point q p.K t i z s
    let l := weight p.K i
    let A := speed q t
    let c := l * anchor q t
    energy q p.K t (i+1) f r (step q p.K t i z v s (gradient f x + (e+b))) ≤
      energy q p.K t i f r s + 2*c*(f z - f r) + l*‖v-r‖^2 + l*A^2*‖b‖^2 -
        2*(l*A)*⟪b, v-r⟫ - 2*c*remainder f z x - 2*(l*A)*remainder f r x +
        2*(l*A)^2*‖e‖^2 + ⟪(-2*(l*A)) • (s.2.1-r), e⟫ := by
  intro x l A c
  let G := gradient f x + (e+b)
  let y := (1+l)⁻¹ • (s.2.1 + l • v - (l*A) • G)
  have hl : 0 < l := weight_pos hp.steps i
  have hm : 0 ≤ mass p.K i := by unfold mass; positivity
  have hy : y - s.2.1 + l • (y - v) = -((l*A) • G) := by
    have hy' : (1+l) • y = s.2.1 + l • v - (l*A) • G :=
      smul_inv_smul₀ (by positivity : 1+l ≠ 0) _
    rw [add_smul, one_smul] at hy'
    rw [smul_sub]
    linear_combination (norm := module) hy'
  have hb : 0 ≤ scale q t * mass p.K i := by
    have := hp.pos
    unfold scale
    positivity
  have ha := accelerated_energy h.convex h.grad h.smooth hb hl.le (next_pos hp t i)
    (scale_split q t p.K i) (smooth_step hp t i) s.1 z s.2.1 y r x _ v e b
    (mix_eq hp t i z s.1 s.2.1) (mix_eq hp t i z s.1 y) hy
  have hc := combine_norm hm hl.le (by positivity) s.2.2 y r
  rw [← mass_next] at hc
  dsimp only [step, energy]
  rw [real_inner_smul_left, real_inner_comm e _]
  dsimp only [G, y, A, l, c, x, point] at ha hc ⊢
  linarith only [ha, hc]

noncomputable def startCost (p : Params) (q : ℝ) (t : ℕ) :=
  if t = 0 then 2048*q^2*p.σ^2 / p.K else 0

lemma pay_innovation (h : Model p f g μ r) (hp : Tuning p q)
    (z x : p.E) (t : ℕ) {i : ℕ} (hi : i < p.K) :
    let l := weight p.K i
    let a := l * speed q t
    2*a^2*(if t = 0 then 4*p.V*remainder f r x + 2*p.σ^2
      else 2*p.V*remainder f z x) ≤
      2*(l*anchor q t)*remainder f z x + 2*a*remainder f r x + l*startCost p q t := by
  have hs := noise_step hp t hi
  have hl := weight_pos hp.steps i
  have hq := hp.pos
  dsimp only [startCost]
  split
  · rename_i ht
    subst t
    simp only [↓reduceIte, speed, height, Nat.cast_zero, zero_add, anchor,
      mul_zero, zero_mul] at hs ⊢
    have hk := hp.steps
    have hw : weight p.K i ≤ 2 / p.K :=
      (le_div_iff₀ (by positivity)).mpr (weight_bound hi)
    have hu := mul_le_mul_of_nonneg_right hw
      (show 0 ≤ weight p.K i * q^2 * p.σ^2 by positivity)
    simp only [div_eq_mul_inv] at hu ⊢
    linarith only [mul_le_mul_of_nonneg_right hs (residual_pos h r x), hu]
  · rename_i ht
    rw [ite_eq_right ht] at hs
    have ha : 0 ≤ weight p.K i * speed q t := by unfold speed height; positivity
    linarith only [mul_le_mul_of_nonneg_right hs (residual_pos h z x),
      mul_nonneg ha (residual_pos h r x)]

noncomputable def allowance (p : Params) (q : ℝ) (t : ℕ) (f : p.E → ℝ)
    (r z v b : p.E) :=
  2*anchor q t*(f z - f r) + ‖v-r‖^2 + speed q t ^ 2 * ‖b‖^2 -
    2*speed q t * ⟪b, v-r⟫ + startCost p q t

noncomputable def advance (p : Params) (g : p.E → p.Ω → p.E) (q : ℝ) (t i : ℕ)
    (z v a : p.E) (s : p.E × p.E × p.E) (ω : p.Ω) :=
  step q p.K t i z v s (estimate t a (g (point q p.K t i z s) ω) (g z ω))

lemma mean_step [IsProbabilityMeasure μ] (h : Model p f g μ r) (hp : Tuning p q)
    (t : ℕ) {i : ℕ} (hi : i < p.K) (z v a : p.E) (s : p.E × p.E × p.E) :
    let F := fun ω => energy q p.K t (i+1) f r (advance p g q t i z v a s ω)
    Integrable F μ ∧ (∫ ω, F ω ∂μ) ≤ energy q p.K t i f r s +
      weight p.K i * allowance p q t f r z v (bias p f t z a) := by
  intro F
  let x := point q p.K t i z s
  let b := bias p f t z a
  let e := innovation (p := p) g f t z x
  let l := weight p.K i
  let A := speed q t
  have hm : Measurable F := by
    have hx := oracle_meas h x
    have hz := oracle_meas h z
    have hf : Measurable f := (continuous_iff_continuousAt.mpr
      (fun y => (h.grad y).continuousAt)).measurable
    unfold F energy advance step mix estimate
    dsimp only
    split <;> fun_prop
  have he (ω : p.Ω) : estimate t a (g x ω) (g z ω) = gradient f x + (e ω + b) := by
    unfold estimate e innovation noise b bias
    split <;> abel
  have hu (ω : p.Ω) := raw_step h hp t i z v s (e ω) b
  obtain ⟨hi', hz, hv, hd⟩ := innovation_moments h t z x
  have hb := centered_bound hm (fun ω => energy_pos h hp.pos t (i+1) _) hi' hz hv
    (show 0 ≤ 2*(l*A)^2 by positivity) hd (fun ω => by
      unfold F advance
      rw [he]
      exact hu ω)
  refine ⟨hb.1, hb.2.trans ?_⟩
  unfold allowance
  dsimp only [l, A, b, x]
  linarith only [pay_innovation h hp z (point q p.K t i z s) t hi]

end LongTails.Proofs.LocalAcceleration
