import LongTails.Proofs.PowerMarginStein

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginSlab

open PowerMarginStein

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma tangent (a : ℝ) : ‖arctan a‖ ≤ 2 := by
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [arctan_lt_pi_div_two a,neg_pi_div_two_lt_arctan a,pi_lt_four]

lemma envelope (a s x : ℝ) (ha : ‖a‖ ≤ 2) :
    1 + (x-s)*(a-x) ≤ 6 + 2*s^2 := by
  rw [Real.norm_eq_abs] at ha
  have hh : a^2 ≤ 4 := by nlinarith [sq_abs a,abs_nonneg a]
  nlinarith [sq_nonneg (2*x-a-s),sq_nonneg (a+s)]

variable {u : E} {f s : E → ℝ} {D : E → E →L[ℝ] ℝ} {B : ℝ}

lemma concentration (hu : ‖u‖ = 1)
    (hd : ∀ x, HasFDerivAt f (D x) x) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, ‖f x‖ ≤ B) (hs : ∀ x, D x u = f x * s x)
    (hi : MemLp s 2 (stdGaussian E))
    (hc : (∫ x, s x ^ 2 * f x ∂stdGaussian E) ≤ ∫ x, f x ∂stdGaussian E)
    (v : E) (a : ℝ) :
    (∫ x, (1 / (1 + (⟪v,x⟫ + a)^2) * ⟪v,u⟫) * f x ∂stdGaussian E)
      ≤ 8 * ∫ x, f x ∂stdGaussian E := by
  let μ := stdGaussian E
  let y (x : E) := ⟪v,x⟫ + a
  let w (x : E) := ⟪u,x⟫
  let k (x : E) := 1 / (1 + y x ^ 2)
  let g (x : E) := arctan (y x) - w x
  let J (x : E) := k x • innerSL ℝ v - innerSL ℝ u
  have hg (x : E) : HasFDerivAt g (J x) x := by
    have hy : HasFDerivAt y (innerSL ℝ v) x := ((innerSL ℝ v).hasFDerivAt).add_const a
    exact ((hasDerivAt_arctan _).comp_hasFDerivAt x hy).sub (innerSL ℝ u).hasFDerivAt
  have hf' : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hfm : AEStronglyMeasurable f μ := hf'.aestronglyMeasurable
  have hfb := ae_of_all μ hb
  have hif : Integrable f μ := Integrable.of_bound hfm B hfb
  have hw : MemLp w 2 μ := IsGaussian.memLp_two_id.const_inner u
  have hik : Integrable k μ := by
    refine Integrable.of_bound (by apply Measurable.aestronglyMeasurable; unfold k y; fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_pos (show 0 < k x by unfold k; positivity)]
    exact (div_le_iff₀ (by positivity : 0 < 1 + y x ^ 2)).mpr (by nlinarith [sq_nonneg (y x)])
  have hig : MemLp g 2 μ := by
    have ha : MemLp (fun x => arctan (y x)) 2 μ :=
      MemLp.of_bound (by unfold y; fun_prop) 2 (ae_of_all _ fun x => tangent _)
    exact ha.sub hw
  let H (x : E) := g x • D x + f x • J x
  have he (x : E) : H x u = (g x * s x + (k x * ⟪v,u⟫ - 1)) * f x := by
    change g x * D x u + f x * (k x * ⟪v,u⟫ - ⟪u,u⟫) = _
    rw [hs,real_inner_self_eq_norm_sq,hu]
    ring
  have h₁ : Integrable (g * f) μ := (hig.integrable (by norm_num)).mul_bdd hfm hfb
  have h₂ : Integrable (fun x => H x u) μ := by
    simp_rw [he]
    exact ((hig.integrable_mul hi).add ((hik.mul_const _).sub (integrable_const _))).mul_bdd hfm hfb
  have h₃ : Integrable (fun x => ⟪u,x⟫ * (g * f) x) μ := by
    simp only [Pi.mul_apply,← mul_assoc]
    exact (hw.integrable_mul hig).mul_bdd hfm hfb
  have hst := stein u (D := H) (fun x => (hg x).mul (hd x)) h₁ h₂ h₃
  have h₄ := (hik.mul_const ⟪v,u⟫).mul_bdd hfm hfb
  have h₅ := hi.integrable_sq.mul_bdd hfm hfb
  have hle := integral_mono (h₄.add h₃) (((hif.const_mul 6).add (h₅.const_mul 2)).add h₂)
    (fun x => by
      simp only [Pi.add_apply,Pi.mul_apply,he,g,w]
      linarith only [mul_le_mul_of_nonneg_right
        (envelope (arctan (y x)) (s x) ⟪u,x⟫ (tangent _)) (hf x)])
  simp only [Pi.add_apply] at hle
  rw [integral_add h₄ h₃,integral_add _ h₂,integral_add (hif.const_mul _) (h₅.const_mul _),
    integral_const_mul,integral_const_mul] at hle
  rotate_left
  · exact (hif.const_mul 6).add (h₅.const_mul 2)
  change (∫ x, k x * ⟪v,u⟫ * f x ∂μ) ≤ 8 * ∫ x, f x ∂μ
  change (∫ x, H x u ∂μ) = _ at hst
  unfold μ at *
  linarith only [hle,hst,hc]

lemma near (hu : ‖u‖ = 1)
    (hd : ∀ x, HasFDerivAt f (D x) x) (hf : ∀ x, 0 ≤ f x)
    (hb : ∀ x, ‖f x‖ ≤ B) (hs : ∀ x, D x u = f x * s x)
    (hi : MemLp s 2 (stdGaussian E))
    (hc : (∫ x, s x ^ 2 * f x ∂stdGaussian E) ≤ ∫ x, f x ∂stdGaussian E)
    {v : E} {r : ℝ} (hr : 0 < r) (hv : r ≤ ⟪v,u⟫) (a : ℝ) {t : ℝ} (ht : 0 < t) :
    (∫ x in {z | |⟪v,z⟫ + a| ≤ t*r}, f x ∂stdGaussian E)
      ≤ 16*t * ∫ x, f x ∂stdGaussian E := by
  let w := (t*r)⁻¹ • v
  let c := (t*r)⁻¹ * a
  let S := {z | |⟪v,z⟫ + a| ≤ t*r}
  have hm : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have h' := concentration hu hd hf hb hs hi hc w c
  have hc' : 1 ≤ t * ⟪w,u⟫ := by
    rw [show ⟪w,u⟫ = (t*r)⁻¹ * ⟪v,u⟫ from real_inner_smul_left _ _ _]
    field_simp
    exact hv
  have hn : 0 ≤ ⟪w,u⟫ := nonneg_of_mul_nonneg_right (by linarith only [hc']) ht
  have hf' : Continuous f := continuous_iff_continuousAt.mpr (fun x => (hd x).continuousAt)
  have hi' : Integrable f (stdGaussian E) := Integrable.of_bound
    hf'.aestronglyMeasurable B (ae_of_all _ hb)
  let k (z : E) := 1 / (1 + (⟪w,z⟫ + c)^2)
  have hi'' : Integrable (fun z => k z * ⟪w,u⟫ * f z) (stdGaussian E) := by
    apply hi'.bdd_mul (c := ⟪w,u⟫) (by apply Measurable.aestronglyMeasurable; unfold k; fun_prop)
    refine ae_of_all _ fun z => ?_
    rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hn,
      abs_of_pos (show 0 < k z by unfold k; positivity)]
    exact mul_le_of_le_one_left hn ((div_le_iff₀ (by positivity :
      0 < 1 + (⟪w,z⟫ + c)^2)).mpr (by nlinarith [sq_nonneg (⟪w,z⟫ + c)]))
  rw [← integral_indicator hm]
  have hle := integral_mono (hi'.indicator hm) (hi''.const_mul (2*t)) (fun z => by
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      have he : ⟪w,z⟫ + c = (t*r)⁻¹ * (⟪v,z⟫ + a) := by
        simp only [w,c,real_inner_smul_left,mul_add]
      have hsmall : |⟪w,z⟫ + c| ≤ 1 := by
        rw [he,abs_mul,abs_of_pos (by positivity),inv_mul_le_iff₀ (by positivity),mul_one]
        exact hz
      have hh : 1/2 ≤ k z := by
        unfold k
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith [sq_abs (⟪w,z⟫ + c),abs_nonneg (⟪w,z⟫ + c)]
      have hq := mul_le_mul_of_nonneg_left hh (mul_nonneg ht.le hn)
      linarith only [mul_le_mul_of_nonneg_right hc' (hf z),
        mul_le_mul_of_nonneg_right hq (hf z)]
    rw [Set.indicator_of_notMem hz]
    have hfz := hf z
    have hk : 0 ≤ k z := by unfold k; positivity
    positivity)
  rw [integral_const_mul] at hle
  unfold k at hle
  linarith only [hle,mul_le_mul_of_nonneg_left h' ht.le]

lemma scale_step {t y : ℝ} (ht : 0 < t) :
    1 / max (t/2) y ≤ 1 / max t y + if y ≤ t then 2/t else 0 := by
  split
  · have h₁ : 0 < max (t/2) y := lt_of_lt_of_le (by positivity) (le_max_left _ _)
    have h₂ : 0 < max t y := lt_of_lt_of_le ht (le_max_left _ _)
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [show (2:ℝ)/t = 1/(t/2) by ring]
    exact one_div_le_one_div_of_le (by positivity) (le_max_left _ _)
  · rename_i h
    rw [max_eq_right (by linarith : t/2 ≤ y),max_eq_right (by linarith : t ≤ y),add_zero]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma inverse_bound {μ : Measure E} {y : E → ℝ}
    (hy : Measurable y) (hf : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (ha : ∀ t : ℝ, 0 < t →
      (∫ x in {z | y z ≤ t}, f x ∂μ) ≤ 16*t * ∫ x, f x ∂μ) (n : ℕ) :
    (∫ x, 1 / max ((1/2:ℝ)^n) (y x) * f x ∂μ) ≤ (1+32*n) * ∫ x, f x ∂μ := by
  have h (t : ℝ) (ht : 0 < t) : Integrable (fun x => 1 / max t (y x) * f x) μ := by
    refine hi.bdd_mul (c := 1 / t) (by apply Measurable.aestronglyMeasurable; fun_prop)
      (ae_of_all _ fun x => ?_)
    have hp : 0 < max t (y x) := ht.trans_le (le_max_left _ _)
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    exact one_div_le_one_div_of_le ht (le_max_left _ _)
  induction n with
  | zero =>
    push_cast
    simp only [pow_zero,mul_zero,add_zero,one_mul]
    apply integral_mono (h 1 one_pos) hi
    intro x
    refine mul_le_of_le_one_left (hf x) ?_
    simpa using one_div_le_one_div_of_le (by norm_num) (le_max_left (1:ℝ) (y x))
  | succ n ih =>
    let t := (1/2:ℝ)^n
    let S := {z | y z ≤ t}
    have ht : 0 < t := by unfold t; positivity
    have hm : MeasurableSet S := measurableSet_le hy measurable_const
    have hb := integral_mono (h (t/2) (by positivity))
        ((h t ht).add ((hi.indicator hm).const_mul (2/t))) (fun x => by
      have hs := mul_le_mul_of_nonneg_right (scale_step (y := y x) ht) (hf x)
      by_cases hx : x ∈ S
      · rw [Pi.add_apply,Set.indicator_of_mem hx]
        rwa [ite_eq_left (show y x ≤ t from hx),add_mul] at hs
      rw [Pi.add_apply,Set.indicator_of_notMem hx,mul_zero,add_zero]
      rwa [ite_eq_right (show ¬y x ≤ t from hx),add_zero] at hs)
    simp only [Pi.add_apply] at hb
    rw [integral_add (h t ht) ((hi.indicator hm).const_mul _), integral_const_mul,
      integral_indicator hm] at hb
    have hc := mul_le_mul_of_nonneg_left (ha t ht) (by positivity : 0 ≤ 2/t)
    rw [← mul_assoc,show 2/t*(16*t) = 32 by field_simp; ring] at hc
    rw [pow_succ,← div_eq_mul_one_div]
    push_cast
    change (∫ x, 1 / max t (y x) * f x ∂μ) ≤ _ at ih
    unfold S at hb
    linarith only [hb,ih,hc]

end LongTails.Proofs.PowerMarginSlab
