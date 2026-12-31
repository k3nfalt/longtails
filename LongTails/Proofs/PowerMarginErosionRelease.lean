import LongTails.Proofs.PowerMarginErosionMoment

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

noncomputable def off (v a : E) := a - ⟪a,v⟫ • v

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma off_smul (v a : E) (t : ℝ) : off v (t • a) = t • off v a := by
  rw [off,real_inner_smul_left,off,smul_sub,smul_smul]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma off_le {v : E} (hv : ‖v‖ = 1) (a : E) : ‖off v a‖ ≤ ‖a‖ := by
  have h : ‖off v a‖^2 ≤ ‖a‖^2 := by
    rw [off,norm_sub_sq_real,real_inner_smul_right,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs]
    nlinarith
  nlinarith [norm_nonneg a]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma off_redraw (v a x y : E) :
    ⟪a,redraw v (x,y)⟫ = ⟪off v a,x⟫ + ⟪v,y⟫ * ⟪a,v⟫ := by
  simp only [redraw,off,inner_add_right,inner_sub_left,real_inner_smul_right,
    real_inner_smul_left]
  ring

lemma bump_release {r : ℝ} (hr : r ∈ Set.Ioc (0:ℝ) 1)
    {v : E} (hv : ‖v‖ = 1) (J : Finset ι) (a : ι → E)
    (ha : ∑ i ∈ J, (r*‖a i‖)^2 ≤ 1) :
    r * exp (-1) * (∫ x, bump J (fun i => off v (a i)) x ∂stdGaussian E) ≤
      (∫ x, bump J a x ∂stdGaussian E) := by
  let f (x : E) := bump J a (x + ((r-1)*⟪v,x⟫) • v)
  have hf : Light f := (bump_light J a).comp (by fun_prop)
  have hi : Integrable (fun p => f (redraw v p)) ((stdGaussian E).prod (stdGaussian E)) :=
    (hf.comp (by unfold redraw; fun_prop)).integrable
  have he := integral_map (μ:=(stdGaussian E).prod (stdGaussian E))
    (show AEMeasurable (redraw v) _ by unfold redraw; fun_prop) hf.meas.aestronglyMeasurable
  rw [redraw_map v hv,integral_prod _ hi] at he
  refine le_trans ?_ (shrink (bump_light J a) hv hr)
  rw [mul_assoc,←integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hr.1.le
  change _ ≤ ∫ x, f x ∂stdGaussian E
  rw [he]
  apply integral_mono ((bump_light J _).integrable.const_mul _) hi.integral_prod_left
  intro x
  let b (i) := (r*⟪a i,v⟫) • v
  let c (i) := ⟪off v (a i),x⟫
  have h₁ : ∑ i ∈ J, ‖b i‖^2 ≤ 1 := by
    refine le_trans (sum_le_sum fun i _ => ?_) ha
    unfold b
    rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_mul,abs_of_pos hr.1]
    exact pow_le_pow_left₀ (mul_nonneg hr.1.le (abs_nonneg _))
      (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans_eq
        (by rw [hv,mul_one])) hr.1.le) 2
  have h₂ (y : E) :
      f (redraw v (x,y)) = exp (-∑ i ∈ J, (⟪b i,y⟫+c i)^2) := by
    unfold f bump
    rw [redraw_inner hv]
    congr 2
    apply sum_congr rfl
    intro i _
    unfold b c
    rw [inner_add_right,off_redraw,real_inner_smul_left,real_inner_smul_right]
    ring
  simp_rw [h₂]
  refine le_trans ?_ (moment J b c)
  unfold bump c
  rw [←exp_add,exp_le_exp,sum_add_distrib]
  linarith only [h₁]

end LongTails.Proofs.PowerMarginErosion
