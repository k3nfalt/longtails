import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

namespace LongTails.Proofs.GaussNewtonMajorization

open Set

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma taylor_remainder (F : E → G) (J : E → E →L[ℝ] G) {L : ℝ}
    (_hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E) :
    ‖F (x + h) - F x - J x h‖ ≤ L / 2 * ‖h‖ ^ 2 := by
  let curve : ℝ → G := fun t ↦ F (x + t • h) - F x - t • J x h
  let boundary : ℝ → ℝ := fun t ↦ L / 2 * t ^ 2 * ‖h‖ ^ 2
  let boundaryDeriv : ℝ → ℝ := fun t ↦ L * t * ‖h‖ ^ 2
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  have hcurve (t : ℝ) : HasDerivAt curve ((J (x + t • h) - J x) h) t := by
    have hf := (hF (x + t • h)).comp_hasDerivAt t (hline t)
    convert (hf.sub_const (F x)).sub ((hasDerivAt_id t).smul_const (J x h)) using 1 <;>
      first | rfl | simp [sub_apply]
  have hboundary (t : ℝ) : HasDerivAt boundary (boundaryDeriv t) t := by
    convert (((hasDerivAt_id t).pow 2).const_mul (L / 2)).mul_const (‖h‖ ^ 2) using 1
    · rfl
    · dsimp [boundaryDeriv]
      norm_num only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
      ring
  have hbound (t : ℝ) (ht : t ∈ Ico (0 : ℝ) 1) :
      ‖(J (x + t • h) - J x) h‖ ≤ boundaryDeriv t := by
    calc
      _ ≤ ‖J (x + t • h) - J x‖ * ‖h‖ := (J (x + t • h) - J x).le_opNorm h
      _ ≤ (L * ‖x + t • h - x‖) * ‖h‖ :=
        mul_le_mul_of_nonneg_right (hJ (x + t • h) x) (norm_nonneg h)
      _ = boundaryDeriv t := by
        simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        dsimp [boundaryDeriv]
        ring
  have hmain := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (a := (0 : ℝ)) (b := 1)
    (fun t _ ↦ (hcurve t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hcurve t).hasDerivWithinAt)
    (show ‖curve 0‖ ≤ boundary 0 by simp [curve, boundary])
    hboundary hbound (show (1 : ℝ) ∈ Icc 0 1 by constructor <;> norm_num)
  simpa [curve, boundary] using hmain

lemma composite_model_error (F : E → G) (J : E → E →L[ℝ] G) (φ : G → ℝ)
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hφ : ∀ u v, |φ u - φ v| ≤ K * ‖u - v‖) (x h : E) :
    |φ (F (x + h)) - φ (F x + J x h)| ≤ K * L / 2 * ‖h‖ ^ 2 := by
  have hr := taylor_remainder F J hL hF hJ x h
  calc
    _ ≤ K * ‖F (x + h) - (F x + J x h)‖ := hφ _ _
    _ = K * ‖F (x + h) - F x - J x h‖ := by rw [sub_add_eq_sub_sub]
    _ ≤ K * (L / 2 * ‖h‖ ^ 2) := mul_le_mul_of_nonneg_left hr hK
    _ = _ := by ring

lemma composite_majorization (F : E → G) (J : E → E →L[ℝ] G) (φ : G → ℝ)
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K)
    (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖)
    (hφ : ∀ u v, |φ u - φ v| ≤ K * ‖u - v‖) (x h : E) :
    φ (F (x + h)) ≤ φ (F x + J x h) + K * L / 2 * ‖h‖ ^ 2 := by
  have hb := (abs_le.mp (composite_model_error F J φ hL hK hF hJ hφ x h)).2
  linarith

lemma norm_majorization (F : E → G) (J : E → E →L[ℝ] G) {L : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E) :
    ‖F (x + h)‖ ≤ ‖F x + J x h‖ + L / 2 * ‖h‖ ^ 2 := by
  have hb := composite_majorization F J (fun y ↦ ‖y‖) hL zero_le_one hF hJ
    (fun u v ↦ by simpa using abs_norm_sub_norm_le u v) x h
  simpa using hb

lemma taylor_remainder_of_differentiable (F : E → G) {L : ℝ}
    (hL : 0 ≤ L) (hF : Differentiable ℝ F)
    (hJ : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖) (x h : E) :
    ‖F (x + h) - F x - fderiv ℝ F x h‖ ≤ L / 2 * ‖h‖ ^ 2 :=
  taylor_remainder F (fderiv ℝ F) hL (fun y ↦ (hF y).hasFDerivAt) hJ x h

lemma composite_majorization_of_differentiable (F : E → G) (φ : G → ℝ)
    {L K : ℝ} (hL : 0 ≤ L) (hK : 0 ≤ K) (hF : Differentiable ℝ F)
    (hJ : ∀ x y, ‖fderiv ℝ F x - fderiv ℝ F y‖ ≤ L * ‖x - y‖)
    (hφ : ∀ u v, |φ u - φ v| ≤ K * ‖u - v‖) (x h : E) :
    φ (F (x + h)) ≤ φ (F x + fderiv ℝ F x h) + K * L / 2 * ‖h‖ ^ 2 :=
  composite_majorization F (fderiv ℝ F) φ hL hK (fun y ↦ (hF y).hasFDerivAt) hJ hφ x h

end LongTails.Proofs.GaussNewtonMajorization
