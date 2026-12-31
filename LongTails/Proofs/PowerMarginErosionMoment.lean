import LongTails.Proofs.PowerMarginErosionScale

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

lemma exp_mean {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg : Integrable g μ) (h : ∀ x, g x ≤ 0) :
    exp (∫ x, g x ∂μ) ≤ ∫ x, exp (g x) ∂μ := by
  let m := ∫ x, g x ∂μ
  have hi : Integrable (fun x => exp (g x)) μ := by
    refine Integrable.of_bound (Real.continuous_exp.comp_aestronglyMeasurable hg.aestronglyMeasurable) 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (exp_pos _).le,exp_le_one_iff]
    exact h _
  have ha : Integrable (fun x => g x - m) μ := hg.sub (integrable_const m)
  have hb := ha.add (integrable_const 1)
  have he := integral_mono (hb.const_mul (exp m)) hi fun x => by
    have ht := mul_le_mul_of_nonneg_left (add_one_le_exp (g x - m)) (exp_pos m).le
    rw [←exp_add,add_sub_cancel] at ht
    exact ht
  simp only [Pi.add_apply] at he
  rw [integral_const_mul,integral_add ha (integrable_const _),integral_sub hg
    (integrable_const _),integral_const,integral_const,probReal_univ,one_smul,one_smul,
    show (∫ x, g x ∂μ)-m = 0 from sub_self _,zero_add,mul_one] at he
  exact he

lemma affine (v : E) (a : ℝ) :
    Integrable (fun x => (⟪v,x⟫+a)^2) (stdGaussian E) ∧
    (∫ x, (⟪v,x⟫+a)^2 ∂stdGaussian E) = ‖v‖^2 + a^2 := by
  have hv : MemLp (fun x => ⟪v,x⟫) 2 (stdGaussian E) :=
    (IsGaussian.memLp_two_id (μ:=stdGaussian E)).const_inner v
  have h := variance_dual_stdGaussian (innerSL ℝ v)
  rw [variance_eq_integral (by fun_prop),integral_strongDual_stdGaussian,
    innerSL_apply_norm] at h
  simp only [sub_zero] at h
  refine ⟨(hv.add (memLp_const a)).integrable_sq,?_⟩
  have h₀ : (∫ x, ⟪v,x⟫ ∂stdGaussian E) = 0 := integral_strongDual_stdGaussian (innerSL ℝ v)
  have hi := ((hv.integrable (by norm_num)).const_mul 2).mul_const a
  simp_rw [add_sq]
  rw [integral_add (show Integrable (fun x => ⟪v,x⟫^2+2*⟪v,x⟫*a) (stdGaussian E) from hv.integrable_sq.add hi) (integrable_const _),
    integral_add hv.integrable_sq hi,integral_mul_const,integral_const_mul,h₀,
    integral_const,probReal_univ,one_smul,mul_zero,zero_mul,add_zero]
  exact congrArg (·+a^2) h

lemma moment (J : Finset ι) (v : ι → E) (a : ι → ℝ) :
    exp (-∑ i ∈ J, (‖v i‖^2+(a i)^2)) ≤
    ∫ x, exp (-∑ i ∈ J, (⟪v i,x⟫+a i)^2) ∂stdGaussian E := by
  have hi (i) (_ : i ∈ J) := (affine (v i) (a i)).1
  have h := exp_mean (integrable_finsetSum _ hi).neg (fun x =>
    neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _))
  simp only [Pi.neg_apply,integral_neg,integral_finsetSum J hi,(affine _ _).2] at h
  exact h

noncomputable def bump (J : Finset ι) (v : ι → E) (x : E) :=
  exp (-∑ i ∈ J, ⟪v i,x⟫^2)

omit [FiniteDimensional ℝ E] in
lemma bump_light (J : Finset ι) (v : ι → E) : Light (bump J v) :=
  ⟨by unfold bump; fun_prop,fun _ => (exp_pos _).le,
    1,fun _ => exp_le_one_iff.mpr (neg_nonpos.mpr (sum_nonneg fun _ _ => sq_nonneg _))⟩

lemma bump_cost (J : Finset ι) (v : ι → E)
    (h : ∀ i ∈ J, ‖v i‖ ≤ 1/4) :
    exp (-(J.card:ℝ)/2) ≤ (∫ x, bump J v x ∂stdGaussian E) := by
  have hl := moment J v (fun _ => 0)
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at hl
  refine le_trans (exp_le_exp.mpr ?_) hl
  have hs := sum_le_sum (s:=J) fun i hi => pow_le_pow_left₀ (norm_nonneg _) (h i hi) 2
  rw [sum_const,nsmul_eq_mul] at hs
  linarith [show (0:ℝ) ≤ J.card by positivity]

end LongTails.Proofs.PowerMarginErosion
