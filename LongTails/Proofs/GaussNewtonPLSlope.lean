import LongTails.Proofs.GaussNewtonWeakConvexity
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set
open scoped RealInnerProductSpace Topology

namespace LongTails.Proofs.GaussNewtonPLSlope

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma residual_hasFDerivAt (F : E → Y) (J : E → E →L[ℝ] Y) (x : E)
    (hF : HasFDerivAt F (J x) x) (hx : F x ≠ 0) :
    HasFDerivAt (fun y ↦ ‖F y‖)
      (‖F x‖⁻¹ • innerSL ℝ ((J x).adjoint (F x))) x := by
  have hn : ‖F x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hd := hF.norm_sq.sqrt (pow_ne_zero 2 hn)
  simp only [Real.sqrt_sq (norm_nonneg _)] at hd
  convert hd using 1
  rw [ContinuousLinearMap.innerSL_apply_comp]
  ext v
  simp only [smul_apply, smul_eq_mul]
  field_simp
  ring

lemma residual_derivative_norm_lower (F : E → Y) (J : E → E →L[ℝ] Y) (x : E)
    {μ : ℝ} (hμ : 0 ≤ μ) (hF : HasFDerivAt F (J x) x) (hx : F x ≠ 0)
    (hPL : μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) :
    Real.sqrt μ ≤ ‖fderiv ℝ (fun y ↦ ‖F y‖) x‖ := by
  rw [(residual_hasFDerivAt F J x hF hx).fderiv]
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg _),
    innerSL_apply_norm]
  have hn : 0 < ‖F x‖ := norm_pos_iff.mpr hx
  have hsq : (Real.sqrt μ * ‖F x‖) ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hμ]
    exact hPL
  have hh := (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
  have hd := (le_div_iff₀ hn).mpr hh
  simpa [div_eq_mul_inv, mul_comm] using hd

lemma residualProx_first_order (F : E → Y) (J : E → E →L[ℝ] Y) (β : ℝ) (x z : E)
    (hF : HasFDerivAt F (J z) z) (hz0 : F z ≠ 0)
    (hz : IsMinOn (GaussNewtonWeakConvexity.residualProx F β x) univ z) :
    fderiv ℝ (fun y ↦ ‖F y‖) z + (2 * β) • innerSL ℝ (z - x) = 0 := by
  have hnorm := residual_hasFDerivAt F J z hF hz0
  have hquad0 := ((hasFDerivAt_id z).sub_const x).norm_sq.const_mul β
  have hquad : HasFDerivAt (fun y : E ↦ β * ‖y - x‖ ^ 2)
      ((2 * β) • innerSL ℝ (z - x)) z := by
    convert! hquad0 using 1
    ext v
    simp [smul_apply]
    ring
  have hsum := hnorm.add hquad
  have hmin := hz.isLocalMin (by simp : univ ∈ 𝓝 z)
  have heq := hmin.hasFDerivAt_eq_zero hsum
  rw [hnorm.fderiv]
  exact heq

lemma residualProx_PL_distance (F : E → Y) (J : E → E →L[ℝ] Y) {μ β : ℝ}
    (hμ : 0 ≤ μ) (hβ : 0 ≤ β) (x z : E)
    (hF : HasFDerivAt F (J z) z) (hz0 : F z ≠ 0)
    (hPL : μ * ‖F z‖ ^ 2 ≤ ‖(J z).adjoint (F z)‖ ^ 2)
    (hz : IsMinOn (GaussNewtonWeakConvexity.residualProx F β x) univ z) :
    Real.sqrt μ ≤ 2 * β * ‖z - x‖ := by
  have hs := residual_derivative_norm_lower F J z hμ hF hz0 hPL
  have heq := residualProx_first_order F J β x z hF hz0 hz
  have hd := add_eq_zero_iff_eq_neg.mp heq
  rw [hd, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β), innerSL_apply_norm] at hs
  exact hs

lemma normModel_PL_progress (F : E → Y) (J : E → E →L[ℝ] Y) {L μ β : ℝ}
    (hL : 0 ≤ L) (hμ : 0 < μ) (hβ : L ≤ β) (hβ0 : 0 < β)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hPL : ∀ x, μ * ‖F x‖ ^ 2 ≤ ‖(J x).adjoint (F x)‖ ^ 2) (x p : E)
    (hp : IsMinOn (GaussNewtonWeakConvexity.normModel F J β x) univ p) :
    ‖F (x + p)‖ ≤ μ / (4 * β) ∨ μ / (72 * β) ≤ ‖F x‖ - ‖F (x + p)‖ := by
  obtain ⟨z, hz⟩ := GaussNewtonWeakConvexity.residualProx_minimum_exists
    F J hL hβ hβ0 hF hJ x
  have hdist := GaussNewtonWeakConvexity.model_prox_distance F J hL hβ hβ0 hF hJ x p z hp hz
  have hsqrt : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have hdist3 : ‖z - x‖ ≤ 3 * ‖p‖ := by
    have hh := mul_le_mul_of_nonneg_right hsqrt (norm_nonneg p)
    nlinarith
  have hmajor := GaussNewtonWeakConvexity.normModel_majorization F J hL hβ hF hJ x p
  have hgap := GaussNewtonWeakConvexity.normModel_gap F J β x p hp
  have hdecrease : β / 2 * ‖p‖ ^ 2 ≤ ‖F x‖ - ‖F (x + p)‖ := by linarith
  by_cases hlarge : μ ≤ 36 * β ^ 2 * ‖p‖ ^ 2
  · right
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 72 * β)).mpr
    have hh := mul_le_mul_of_nonneg_left hdecrease (by positivity : (0 : ℝ) ≤ 72 * β)
    nlinarith
  · left
    have hzroot : F z = 0 := by
      by_contra hn
      have hs := residualProx_PL_distance F J hμ.le hβ0.le x z (hF z) hn (hPL z) hz
      have hsmul := mul_le_mul_of_nonneg_left hdist3 (by positivity : (0 : ℝ) ≤ 2 * β)
      have hsix : Real.sqrt μ ≤ 6 * β * ‖p‖ := by nlinarith
      have hsq := sq_le_sq₀ (Real.sqrt_nonneg μ) (by positivity) |>.2 hsix
      rw [Real.sq_sqrt hμ.le] at hsq
      apply hlarge
      nlinarith
    have hroot := GaussNewtonWeakConvexity.normModel_root_comparison F J hL hβ hF hJ x p z hp hzroot
    have hsq := sq_le_sq₀ (norm_nonneg (z - x)) (by positivity) |>.2 hdist3
    have hmult := mul_le_mul_of_nonneg_left hsq hβ0.le
    have hnext : ‖F (x + p)‖ ≤ 9 * β * ‖p‖ ^ 2 := by nlinarith
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * β)).mpr
    have hh := mul_le_mul_of_nonneg_left hnext (by positivity : (0 : ℝ) ≤ 4 * β)
    nlinarith

end LongTails.Proofs.GaussNewtonPLSlope
