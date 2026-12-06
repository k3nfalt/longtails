import LongTails.Proofs.GaussNewton.AffineSystems
import LongTails.Proofs.GaussNewton.Implementation
import Mathlib.Analysis.InnerProductSpace.Calculus

open scoped RealInnerProductSpace
namespace GaussNewtonJMLR.LocalExamples
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

theorem least_squares_derivative (F : E → Y) (J : E →L[ℝ] Y) {x : E}
    (hF : HasFDerivAt F J x) :
    HasFDerivAt (fun z ↦ ‖F z‖^2/2) (innerSL ℝ (J.adjoint (F x))) x := by
  have h := hF.norm_sq.const_mul (1/2 : ℝ)
  convert h using 1
  · ext z
    ring
  · ext v
    simp [J.adjoint_inner_left]

omit [CompleteSpace Y] in

theorem least_squares_second_on_line (F V : ℝ → Y) (A : Y) (t : ℝ)
    (hF : ∀ s, HasDerivAt F (V s) s) (hV : HasDerivAt V A t) :
    HasDerivAt (deriv (fun s ↦ ‖F s‖^2/2)) (‖V t‖^2 + ⟪F t,A⟫) t := by
  have h (s : ℝ) : deriv (fun z ↦ ‖F z‖^2/2) s = ⟪F s, V s⟫ := by
    have h₁ := (hF s).hasFDerivAt.norm_sq.const_mul (1/2 : ℝ)
    have h₂ := h₁.hasDerivAt.deriv
    convert h₂ using 1
    · congr 1; ext; ring
    · simp
  rw [funext h]
  simpa [real_inner_self_eq_norm_sq, add_comm] using (hF t).inner ℝ hV

theorem orthogonal_change (U : E ≃ₗᵢ[ℝ] E) (F : E → Y) (J : E → E →L[ℝ] Y)
    {L : ℝ} (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x-J y‖ ≤ L*‖x-y‖) :
    let K (x : E) := (J (U x)).comp (U : E →L[ℝ] E)
    (∀ x, HasFDerivAt (F ∘ U) (K x) x) ∧
    (∀ x y, ‖K x-K y‖ ≤ L*‖x-y‖) ∧
    (∀ x v, ‖(K x).adjoint v‖ = ‖(J (U x)).adjoint v‖) := by
  dsimp only
  refine ⟨fun x ↦ (hF _).comp x (U : E →L[ℝ] E).hasFDerivAt,?_,?_⟩
  · intro x y
    rw [← ContinuousLinearMap.sub_comp, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]
    simpa only [← U.map_sub,U.norm_map] using hJ (U x) (U y)
  · intro x v
    rw [ContinuousLinearMap.adjoint_comp, U.adjoint_eq_symm]
    exact U.symm.norm_map _

theorem model_derivatives (r : Y) (J : E →L[ℝ] Y) (M : ℝ) (h : E) :
    HasFDerivAt (GaussNewtonJMLR.Implementation.model r J M)
      (innerSL ℝ (GaussNewtonJMLR.Implementation.modelGradient r J M h)) h ∧
    HasFDerivAt (GaussNewtonJMLR.Implementation.modelGradient r J M)
      ((‖r‖)⁻¹ • (J.adjoint.comp J) + M • ContinuousLinearMap.id ℝ E) h := by
  have affine : HasFDerivAt (fun v ↦ r + J v) J h :=
    J.hasFDerivAt.const_add r
  have fit := (least_squares_derivative (fun v ↦ r+J v) J affine).const_mul ‖r‖⁻¹
  have pen := (least_squares_derivative (fun v : E ↦ v) (ContinuousLinearMap.id ℝ E)
    (hasFDerivAt_id h)).const_mul M
  constructor
  · convert ((fit.const_add (‖r‖/2)).add pen) using 1
    · ext v
      unfold GaussNewtonJMLR.Implementation.model
      simp [div_eq_mul_inv]
      ring
    · ext v
      simp [GaussNewtonJMLR.Implementation.modelGradient,ContinuousLinearMap.adjoint_inner_left]
  · exact ((J.adjoint.hasFDerivAt.comp h affine).const_smul ‖r‖⁻¹).add
      ((hasFDerivAt_id h).const_smul M)

theorem regular_roots_trap :
    let F := fun x : ℝ ↦ 1-x^2
    (∀ x, HasDerivAt F (-2*x) x) ∧
    (∀ x, F x=0 → (-2*x)^2=4) ∧ F 0=1 ∧
    (∀ β : ℝ, 0 < β → ∀ h : ℝ, h ≠ 0 →
      |F 0| < |F 0 + (-2*0)*h| + β/2*h^2 ∧
      1 < 1/2+(F 0+(-2*0)*h)^2/2+β/2*h^2) := by
  dsimp only
  refine ⟨fun x ↦ ?_, fun x hx ↦ by nlinarith, by norm_num, ?_⟩
  · convert (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).pow 2) using 1
    · rfl
    · simp [id_eq]
  · intro β hβ h hh
    norm_num
    have := mul_pos (half_pos hβ) (sq_pos_of_ne_zero hh)
    exact this

end
end GaussNewtonJMLR.LocalExamples
