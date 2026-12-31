import LongTails.Proofs.PowerMarginShell
import LongTails.Proofs.PowerMarginHash

open Real MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRadius

open PowerMarginShell PowerMarginHash

variable {d : ℕ}

lemma outward : (∫ g, exp (‖g‖ ^ 2 / 4) ∂stdGaussian (Space d)) = (√2)^d := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hm : Measurable (fun x : Fin d → ℝ => ∑ i, x i • b i) := by fun_prop
  rw [stdGaussian_eq_map_pi_orthonormalBasis b,integral_map hm.aemeasurable (by fun_prop)]
  have he (x : Fin d → ℝ) : exp (‖∑ i, x i • b i‖^2 / 4) = ∏ i, exp ((x i)^2/4) := by
    have hn : ‖∑ i, x i • b i‖^2 = ∑ i, x i ^ 2 := by
      rw [← b.sum_sq_inner_right (∑ i, x i • b i)]
      congr 1; funext j
      rw [inner_sum]
      simp_rw [inner_smul_right, orthonormal_iff_ite.mp b.orthonormal]
      simp
    rw [hn, Finset.sum_div,exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => exp (x^2 / 4))]
  simp [OracleTemplate.GaussianVariational.gaussian_exp_quarter.2]

lemma outside (hd : 0 < d) :
    (stdGaussian (Space d)).real {x | ‖(√d)⁻¹ • x‖ ∉ Set.Icc (1/3:ℝ) 2} ≤
      2*(9/10:ℝ)^d := by
  let μ := stdGaussian (Space d)
  let U := {x : Space d | ‖(√d)⁻¹ • x‖ ∉ Set.Icc (1/3:ℝ) 2}
  have hm : MeasurableSet U :=
    (measurableSet_Icc.preimage (show Measurable (fun x : Space d => ‖(√d)⁻¹ • x‖)
      by fun_prop)).compl
  have hi : Integrable (fun g => exp (-‖g‖ ^ 2 / 2)) μ := by
    by_contra h
    have hh := inward (n:=d)
    rw [integral_undef h] at hh
    exact (ne_of_gt (by positivity)) hh.symm
  have ho : Integrable (fun g => exp (‖g‖ ^ 2 / 4)) μ := by
    by_contra h
    have hh := outward (d:=d)
    rw [integral_undef h] at hh
    exact (ne_of_gt (by positivity)) hh.symm
  have hh := (hi.const_mul (exp ((d:ℝ)*(1/8)))).add (ho.const_mul (exp ((d:ℝ)*(-1))))
  rw [←integral_indicator_one hm]
  refine le_trans (integral_mono ((integrable_const _).indicator hm) hh ?_) ?_
  · intro x
    rw [Set.indicator_apply,Pi.add_apply]
    split
    next hx =>
      change ‖(√d)⁻¹ • x‖ ∉ Set.Icc (1/3:ℝ) 2 at hx
      rw [norm_smul,Real.norm_of_nonneg (by positivity),Set.mem_Icc,
        le_inv_mul_iff₀ (by positivity),inv_mul_le_iff₀ (by positivity)] at hx
      rw [Pi.one_apply,←exp_add,←exp_add]
      have h₁ := sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)
      rcases not_and_or.mp hx with h|h
      · apply le_add_of_le_of_nonneg _ (exp_pos _).le
        rw [one_le_exp_iff]
        nlinarith [norm_nonneg x]
      apply le_add_of_nonneg_of_le (exp_pos _).le
      rw [one_le_exp_iff]
      nlinarith [norm_nonneg x,sqrt_nonneg (d:ℝ)]
    positivity
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul _) (ho.const_mul _),integral_const_mul,integral_const_mul,
    inward,outward,exp_nat_mul,exp_nat_mul,←mul_pow,←mul_pow,two_mul]
  apply add_le_add <;> apply pow_le_pow_left₀ (by positivity)
  · have he := add_one_le_exp (-(1/8))
    rw [exp_neg,le_inv_comm₀ (by norm_num) (by positivity)] at he
    have hu : √(1/2) ≤ (3/4:ℝ) := by rw [sqrt_le_iff]; norm_num
    nlinarith [exp_pos (1/8)]
  rw [exp_neg]
  have he : exp 1 ≥ 2 := by linarith [add_one_le_exp 1]
  rw [inv_mul_le_iff₀ (by positivity)]
  linarith [show √(2:ℝ) ≤ 3/2 by rw [sqrt_le_iff]; norm_num]

end LongTails.Proofs.PowerMarginRadius
