import LongTails.Proofs.PowerMarginPanelRows

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Gram

lemma tilt {r : ℝ} (hr : |r| ≤ 1/2) :
    (∫ g, exp (r/2*‖g‖^2) ∂stdGaussian (Point d)) = (√(1/(1-r)))^d := by
  have h : 0 < 1-r := by linarith [(abs_le.mp hr).2]
  have hp (x : ℝ) : gaussianPDFReal 0 1 x * exp (r/2*x^2) =
      (√(2 * π))⁻¹ * exp (-((1-r)/2) * x^2) := by
    rw [gaussianPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have hv : (∫ x, exp (r/2*x^2) ∂gaussianReal 0 1) = √(1/(1-r)) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp only [smul_eq_mul]
    simp_rw [hp]
    rw [integral_const_mul,integral_gaussian,← div_eq_inv_mul,
      ← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  rw [←map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  have he (x : Fin d → ℝ) : exp (r/2*‖(WithLp.toLp 2 x : Point d)‖^2) =
      ∏ i, exp (r/2*(x i)^2) := by rw [EuclideanSpace.real_norm_sq_eq,mul_sum,exp_sum]
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod (f := fun _ x => exp (r/2*x^2))]
  simp [hv]

noncomputable def fuel (r : ℝ) (g : Point d) :=
  exp (r/2*(‖g‖^2-d))

lemma fuel_int (hd : 1 ≤ (d:ℝ)) (r : ℝ) (hr : |r| = 1/(2*√d)) :
    Integrable (fuel r) (stdGaussian (Point d)) ∧
      (∫ g, fuel r g ∂stdGaussian (Point d)) ≤ 3 := by
  have h₁ : 0 < (d:ℝ) := by linarith
  have h₂ : |r| ≤ 1/2 := by
    rw [hr]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [one_le_sqrt.mpr hd])
  have h : 0 < 1-r := by linarith [(abs_le.mp h₂).2]
  have he : (∫ g, fuel r g ∂stdGaussian (Point d)) =
      exp (-r/2*d)*(√(1/(1-r)))^d := by
    rw [←tilt h₂,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [fuel,←exp_add]; congr 1; ring
  refine ⟨by by_contra hi; rw [integral_undef hi] at he; exact (by positivity :
    0 < exp (-r/2*d)*(√(1/(1-r)))^d).ne he,?_⟩
  rw [he,←log_le_log_iff (by positivity) (by norm_num),log_mul (by positivity)
    (by positivity),log_exp,log_pow,log_sqrt (by positivity)]
  have ht : log (1/(1-r)) ≤ r+2*r^2 := by
    refine (log_le_sub_one_of_pos (by positivity : 0 < 1/(1-r))).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ h]
    linarith [mul_le_mul_of_nonneg_right (abs_le.mp h₂).2 (sq_nonneg r)]
  have hu : (d:ℝ)*r^2 = 1/4 := by
    rw [←sq_abs,hr,div_pow,mul_pow,sq_sqrt h₁.le]; field_simp; norm_num
  have hj : 1 ≤ log 3 := (le_log_iff_exp_le (by norm_num)).mpr (by linarith [exp_one_lt_d9])
  linarith only [hu,hj,mul_le_mul_of_nonneg_left ht h₁.le]

end Gram

end LongTails.Proofs.PowerMarginPanel
