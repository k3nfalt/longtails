import LongTails.Proofs.TimedLocalPool

open MeasureTheory LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedLocal

noncomputable section

variable {p : Params} {f : Point p → ℝ} {g : Point p → p.Ω → Point p} {r : Point p}
  {μ : Measure p.Ω} {q : ℝ} {K : ℕ}
  {ν : Measure (ℕ → p.Ω)} {η : Measure (ℕ → ℕ → p.Ω)} {P : Measure (Samples p)}

def bounded (p : Params) (s : Value p) : Prop := ‖s.1‖ ≤ p.D ∧ ‖s.2‖ ≤ p.D

lemma mix_bound (t : ℕ) {z v : Point p} (hz : ‖z‖ ≤ p.D) (hv : ‖v‖ ≤ p.D) :
    ‖mix t z v‖ ≤ p.D := by
  unfold mix
  have ht : 0 < height t := by unfold height; positivity
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ ht]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by norm_num)]
  unfold height
  linarith only [mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg (α := ℝ) t), hv]

lemma walk_bound (hp : Tuning p K q) (t : ℕ) (z v c a : Point p)
    (n i : ℕ) (s : Value p) (ξ : ℕ → p.Ω) (hs : bounded p s) :
    bounded p (walk p g q K t z v c a n i s ξ) := by
  induction n generalizing i s ξ with
  | zero => exact hs
  | succ n ih =>
    rw [walk]
    apply ih
    let y := (advance p g q K t i z v c a s (ξ 0)).1
    have hy : ‖y‖ ≤ p.D := OracleTemplate.norm_clip_le hp.radius.le _
    refine ⟨hy, ?_⟩
    change ‖mean K i s.2 y‖ ≤ p.D
    have hm := mass_nn K i
    have hw := weight_pos hp.steps i
    have ht : 0 < mass K (i+1) := by rw [mass_next]; positivity
    unfold mean
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ ht]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hm,
      abs_of_pos hw,mass_next,add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hs.2 hm) (mul_le_mul_of_nonneg_left hy hw.le)

lemma epoch_bound (hp : Tuning p K q) (t : ℕ) (s : Value p) (ξ ζ : ℕ → ℕ → p.Ω)
    (hs : bounded p s) : bounded p (epoch p K q g t s ξ ζ) := by
  let c := center p (mix t s.1 s.2)
  let a := estimate p K g c ξ
  let w := walk p g q K t s.1 s.2 c a K 0 (s.2,s.2) (ζ 0)
  have hw : bounded p w := walk_bound hp _ _ _ _ _ _ _ _ _ ⟨hs.2,hs.2⟩
  simp only [epoch,run_walk]
  change bounded p (finish t s.1 w)
  refine ⟨mix_bound t hs.1 hw.2, ?_⟩
  change ‖(2 : ℝ)⁻¹ • (w.1 + w.2)‖ ≤ p.D
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  linarith only [norm_add_le w.1 w.2,hw.1,hw.2]

lemma epoch_meas (h : Model p f g μ r) (K : ℕ) (q : ℝ) (t : ℕ)
    {X : Type*} [MeasurableSpace X] {s : X → Value p} {ξ ζ : X → ℕ → ℕ → p.Ω}
    (hs : Measurable s) (hx : Measurable ξ) (hy : Measurable ζ) :
    Measurable (fun x => epoch p K q g t (s x) (ξ x) (ζ x)) := by
  have hc := (center_meas p).comp
    (show Measurable (fun x => mix t (s x).1 (s x).2) by unfold mix; fun_prop)
  have ha := estimate_meas h K hc hx
  have hw := measurable_walk h q K t K 0 hs.fst hs.snd hc ha (hs.snd.prodMk hs.snd)
    ((measurable_pi_apply 0).comp hy)
  simp only [Function.comp_def] at hw
  simp only [epoch,run_walk,finish,mix] at hw ⊢
  fun_prop

lemma train_meas (h : Model p f g μ r) (K : ℕ) (q : ℝ) (n t : ℕ)
    {X : Type*} [MeasurableSpace X] {s : X → Value p} {ξ : X → Samples p}
    (hs : Measurable s) (hx : Measurable ξ) :
    Measurable (fun x => train p K q g n t (s x) (ξ x)) := by
  induction n generalizing t s ξ with
  | zero => exact hs
  | succ n ih =>
    simp only [train]
    exact ih _ (epoch_meas h _ _ _ hs ((measurable_pi_apply 0).comp hx)
      ((measurable_pi_apply 1).comp hx)) (by fun_prop)

def penalty (p : Params) (K : ℕ) (q : ℝ) (t : ℕ) :=
  2*speed q t^2 * (p.σ^2 / (p.m * (K : ℝ))) +
    2*speed q t*p.D*tolerance p + 4*speed q t^2*tolerance p^2

def charge (p : Params) (K : ℕ) (q : ℝ) (t : ℕ) (f : Point p → ℝ)
    (g : Point p → p.Ω → Point p) (r : Point p) (s : Value p) (ξ : ℕ → ℕ → p.Ω) :=
  let c := center p (mix t s.1 s.2)
  let a := raw p K g c ξ
  (‖s.2-r‖^2 + allowance p q t f r s.1 s.2 (a-gradient f c) (estimate p K g c ξ - a))/2

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure η]

lemma charge_bound (h : Model p f g μ r) (hp : Tuning p K q)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (hw : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν η)
    (t : ℕ) (s : Value p) :
    Integrable (charge p K q t f g r s) η ∧
      (∫ ξ, charge p K q t f g r s ξ ∂η) ≤ outer p q t f r s + penalty p K q t := by
  let c := center p (mix t s.1 s.2)
  let B := fun ξ => raw p K g c ξ - gradient f c
  let D := fun ξ => ‖estimate p K g c ξ - raw p K g c ξ‖
  have hc : ‖c‖ ≤ p.D := OracleTemplate.norm_clip_le hp.radius.le _
  obtain ⟨hi,hz,hv,hb⟩ := raw_stats h hp hd hw c
  obtain ⟨hi',hd'⟩ := pool_error h hp hd hw hc
  let A := speed q t
  let C := outer p q t f r s + 4*A^2*tolerance p^2
  have he : charge p K q t f g r s = fun ξ =>
      C + 2*A^2*‖B ξ‖^2 - A*⟪s.2-r, B ξ⟫ + 2*A*p.D*D ξ := by
    funext ξ
    rw [real_inner_comm]
    unfold charge allowance B D C outer A c
    dsimp only
    ring
  have hiB : Integrable B η := hi
  have hvB : Integrable (fun ξ => ‖B ξ‖^2) η := hv
  have hiD : Integrable D η := hi'
  have hu := hvB.const_mul (2*A^2)
  have hl := (hiB.const_inner (𝕜 := ℝ) (s.2-r)).const_mul A
  have hj := hiD.const_mul (2*A*p.D)
  rw [he]
  refine ⟨(((integrable_const C).add hu).sub hl).add hj, ?_⟩
  erw [integral_add (((integrable_const C).add hu).sub hl) hj,
    integral_sub ((integrable_const C).add hu) hl, integral_add (integrable_const C) hu,
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner hiB, integral_const_mul]
  change (∫ ξ, B ξ ∂η) = 0 at hz
  rw [hz,inner_zero_right]
  have hA : 0 < A := by have := hp.pos; unfold A speed height; positivity
  have hD := hp.radius
  change (∫ ξ, D ξ ∂η) ≤ _ at hd'
  change (∫ ξ, ‖B ξ‖^2 ∂η) ≤ _ at hb
  have h1 := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*A^2 by positivity)
  have h2 := mul_le_mul_of_nonneg_left hd' (show 0 ≤ 2*A*p.D by positivity)
  unfold penalty C A at *
  linarith only [h1,h2]

omit [IsProbabilityMeasure η] in
lemma epoch_energy (h : Model p f g μ r) (hp : Tuning p K q)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (hw : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν η)
    (t : ℕ) (s : Value p) (hs : bounded p s) (ξ : ℕ → ℕ → p.Ω) :
    let F := fun ζ => outer p q (t+1) f r (epoch p K q g t s ξ ζ)
    Integrable F η ∧ (∫ ζ, F ζ ∂η) ≤ charge p K q t f g r s ξ := by
  let c := center p (mix t s.1 s.2)
  let a := raw p K g c ξ
  have hh := inner_bound h hp hd t s.1 s.2 c (a - gradient f c) (estimate p K g c ξ - a)
    (center_error hp.toValid (mix_bound t hs.1 hs.2))
  rw [show gradient f c + (a - gradient f c) + (estimate p K g c ξ - a) =
    estimate p K g c ξ by abel] at hh
  let G := fun ζ => outer p q (t+1) f r
    (runPairs g (plan p.D q K t s.1 s.2 c (estimate p K g c ξ) K 0 (s.2,s.2)) ζ)
  have hm : Measurable G := by
    have hf := loss_meas h
    have hw' := measurable_walk h q K t K 0 (z := fun _ => s.1) (v := fun _ => s.2)
      (c := fun _ => c) (a := fun _ => estimate p K g c ξ) (s := fun _ => (s.2,s.2))
      measurable_const measurable_const measurable_const measurable_const
      measurable_const (measurable_id (α := ℕ → p.Ω))
    simp only [G,run_walk,outer,finish,mix]
    fun_prop
  have hm' : MeasurePreserving (fun ζ : ℕ → ℕ → p.Ω => ζ 0) η ν :=
    ⟨hw.measurable 0,hw.marginal 0⟩
  exact ⟨hm'.integrable_comp_of_integrable hh.1,(transfer hm' hm).le.trans hh.2⟩

set_option maxHeartbeats 800000 in
lemma train_energy [IsProbabilityMeasure P] (h : Model p f g μ r) (hp : Tuning p K q)
    (hd : IID (fun i (ξ : ℕ → p.Ω) => ξ i) μ ν)
    (hw : IID (fun i (ξ : ℕ → ℕ → p.Ω) => ξ i) ν η)
    (hs : IID (fun i (ξ : Samples p) => ξ i) η P) (R : ℕ)
    (n t : ℕ) (ht : t+n = R) (s : Value p) (hb : bounded p s) :
    let F := fun ξ => outer p q R f r (train p K q g n t s ξ)
    Integrable F P ∧ (∫ ξ, F ξ ∂P) ≤ outer p q t f r s + n * penalty p K q (R-1) := by
  induction n generalizing s t with
  | zero =>
    simp only [Nat.add_zero] at ht
    subst t
    simp [train]
  | succ n ih =>
    intro F
    have hm : Measurable F := by
      have hf := loss_meas h
      have hm := train_meas h K q (n+1) t (s := fun _ => s)
        measurable_const (measurable_id (α := Samples p))
      unfold F outer
      fun_prop
    have hn : ∀ ξ, 0 ≤ F ξ := fun _ => outer_pos h hp.pos _ _
    let C := (n : ℝ) * penalty p K q (R-1)
    have hh := charge_bound h hp hd hw t s
    have hh' := stream_bound hs hm hn (hh.1.add (integrable_const C)) (fun ξ => by
      have h0 := epoch_energy h hp hd hw t s hb ξ
      have hm' : Measurable (fun ζ : Samples p => F (Stream'.cons ξ ζ)) := by
        apply hm.comp
        refine Measurable.of_eval ?_
        rintro (_|k)
        · exact measurable_const
        · exact measurable_pi_apply k
      have hv := stream_bound hs hm' (fun _ => hn _) (h0.1.add (integrable_const C))
        (fun ζ => ih (t+1) (by omega) (epoch p K q g t s ξ ζ) (epoch_bound hp t s ξ ζ hb))
      refine ⟨hv.1,hv.2.trans ?_⟩
      erw [integral_add h0.1 (integrable_const C),integral_const,probReal_univ,one_smul]
      exact add_le_add_left h0.2 _)
    refine ⟨hh'.1,hh'.2.trans ?_⟩
    erw [integral_add hh.1 (integrable_const C),integral_const,probReal_univ,one_smul]
    have hq := hp.pos
    have hd' := hp.radius
    have ht' := tol_pos hp.toValid
    have hlt : (t : ℝ) ≤ ((R-1 : ℕ) : ℝ) := by exact_mod_cast (show t ≤ R-1 by omega)
    have hu : penalty p K q t ≤ penalty p K q (R-1) := by
      unfold penalty speed height
      gcongr
    unfold C
    push_cast
    linarith only [hh.2,hu]

end

end LongTails.Proofs.TimedLocal
