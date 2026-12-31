import LongTails.Proofs.PowerMarginMellin
import LongTails.Proofs.SymmetricReverseFisherHermite

open MeasureTheory ProbabilityTheory Real

namespace LongTails.Proofs.PowerMarginHeat

open PowerMarginMellin SymmetricReverseFisherGaussian SymmetricReverseFisherHermite SymmetricReverseFisherScalar

noncomputable def flux (s t : ℝ) := -6*s*t+4*s^2*t^3

variable {s t b σ : ℝ}

lemma square (hb : 0 < b) (h : b^2 = 1 - 2*s*σ^2) (t z : ℝ) :
    gaussianPDFReal 0 1 (b*z-2*s*σ*t) *
        bend (s/b^2) (t+σ*(b*z-2*s*σ*t)) =
      exp (-(s*t^2)) * (gaussianPDFReal 0 1 z * flux (s/b^2) (b^2*t+σ*b*z)) := by
  have ht : t+σ*(b*z-2*s*σ*t) = b^2*t+σ*b*z := by rw [h]; ring
  rw [ht]
  have he : -(b*z-2*s*σ*t)^2/2 - s/b^2*(b^2*t+σ*b*z)^2 =
      -(s*t^2) + -z^2/2 := by
    rw [show b^2*t+σ*b*z=b*(b*t+σ*z) by ring,mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity : b^2 ≠ 0)]
    linear_combination -(z^2/2+s*t^2) * h
  unfold bend flux
  rw [gaussianPDFReal_def]
  simp only [sub_zero, NNReal.coe_one, mul_one]
  rw [show exp (-(s*t^2)) * ((√(2*π))⁻¹ * exp (-z^2/2) *
        (-6*(s/b^2)*(b^2*t+σ*b*z)+4*(s/b^2)^2*(b^2*t+σ*b*z)^3)) =
      (√(2*π))⁻¹ * exp (-(s*t^2)+ -z^2/2) *
        (-6*(s/b^2)*(b^2*t+σ*b*z)+4*(s/b^2)^2*(b^2*t+σ*b*z)^3) by rw [exp_add]; ring,
    ← he,sub_eq_add_neg (-(b*z-2*s*σ*t)^2/2),exp_add]
  ring

lemma third : (∫ z : ℝ, z^3 ∂gaussianReal 0 1) = 0 := by
  have hd (x : ℝ) : HasDerivAt (fun y : ℝ => y^2) (2*x) x := by
    convert (hasDerivAt_id' x).pow 2 using 1; simp
  have h := gaussian_stein 0 _ _ hd (integrable_gaussian_power 2)
    (IsGaussian.integrable_id.const_mul 2)
    (by convert integrable_gaussian_power 3 using 1; ext x; ring)
  simp_rw [sub_zero,show ∀ z : ℝ, z*z^2 = z^3 from by intro; ring] at h
  rw [integral_const_mul,integral_id_gaussianReal] at h
  linarith

lemma cubic (r u v : ℝ) :
    (∫ z, flux r (u+v*z) ∂gaussianReal 0 1) = flux r u + 12*r^2*u*v^2 := by
  let A := -6*r*v+12*r^2*u^2*v
  let B := 12*r^2*u*v^2
  let C := 4*r^2*v^3
  have he (z : ℝ) : flux r (u+v*z) = flux r u + (A*z + (B*z^2+C*z^3)) := by
    unfold flux A B C; ring
  have h₁ : Integrable (fun z : ℝ => A*z) (gaussianReal 0 1) := IsGaussian.integrable_id.const_mul _
  have h₂ := (integrable_gaussian_power 2).const_mul B
  have h₃ := (integrable_gaussian_power 3).const_mul C
  simp_rw [he]
  erw [integral_add (integrable_const _) (h₁.add (h₂.add h₃)),integral_add h₁ (h₂.add h₃),
    integral_add h₂ h₃,integral_const_mul,integral_const_mul,integral_const_mul,third,
    gaussian_second_moment,integral_id_gaussianReal]
  simp [B]

lemma change (g : ℝ → ℝ) (hb : 0 < b) (u : ℝ) :
    (∫ x, g x) = b * ∫ z, g (b*z-u) := by
  simp only [sub_eq_add_neg]
  rw [Measure.integral_comp_mul_left (fun x => g (x + -u)) b, integral_add_right_eq_self,
    smul_eq_mul,abs_of_pos (inv_pos.mpr hb),mul_inv_cancel_left₀ hb.ne']

lemma transfer (hb : 0 < b) (h : b^2 = 1 - 2*s*σ^2) (t : ℝ) :
    (∫ z, bend (s/b^2) (t+σ*z) ∂gaussianReal 0 1) = b^3 * bend s t := by
  have hh := cubic (s/b^2) (b^2*t) (σ*b)
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero] at hh ⊢
  simp only [smul_eq_mul] at hh ⊢
  rw [change _ hb (2*s*σ*t)]
  simp_rw [square hb h]
  rw [integral_const_mul,hh]
  unfold flux bend
  field_simp
  linear_combination 6*s*t*h

end LongTails.Proofs.PowerMarginHeat
