import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

open scoped RealInnerProductSpace
namespace GaussNewtonJMLR.Implementation
noncomputable section

variable {E Y W : Type*}
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable [NormedAddCommGroup W] [InnerProductSpace ℝ W]

def model (r : Y) (J : E →L[ℝ] Y) (M : ℝ) (h : E) : ℝ :=
  ‖r‖ / 2 + ‖r + J h‖ ^ 2 / (2 * ‖r‖) + M / 2 * ‖h‖ ^ 2

variable [CompleteSpace E] [CompleteSpace Y]

def modelGradient (r : Y) (J : E →L[ℝ] Y) (M : ℝ) (h : E) : E :=
  (‖r‖)⁻¹ • J.adjoint (r + J h) + M • h

theorem model_expansion (r : Y) (J : E →L[ℝ] Y) (M : ℝ) (h v : E) :
    model r J M v - model r J M h =
      ⟪modelGradient r J M h, v - h⟫ + ‖J (v - h)‖ ^ 2 / (2 * ‖r‖) +
        M / 2 * ‖v - h‖ ^ 2 := by
  have h₁ := norm_add_sq_real (r + J h) (J (v - h))
  have h₂ := norm_add_sq_real h (v - h)
  rw [show r + J h + J (v - h) = r + J v by rw [map_sub]; abel] at h₁
  rw [show h + (v - h) = v by abel] at h₂
  simp only [model, modelGradient, inner_add_left, real_inner_smul_left,
    ContinuousLinearMap.adjoint_inner_left]
  rw [h₁, h₂, inner_add_left]
  ring

theorem inexact_test (r : Y) (J : E →L[ℝ] Y) {M : ℝ} (hM : 0 < M) (h v : E)
    (htest : ‖modelGradient r J M h‖ ^ 2 ≤ M * (model r J M 0 - model r J M h)) :
    (2 : ℝ) / 3 * (model r J M 0 - model r J M v) ≤ model r J M 0 - model r J M h := by
  let g := modelGradient r J M h
  have he := model_expansion r J M h v
  have hcs : -(‖g‖ * ‖v - h‖) ≤ ⟪g, v - h⟫ :=
    (abs_le.mp (abs_real_inner_le_norm g (v - h))).1
  have hrem : 0 ≤ ‖J (v - h)‖ ^ 2 / (2 * ‖r‖) := by positivity
  change ‖g‖ ^ 2 ≤ _ at htest
  change _ = ⟪g, v - h⟫ + _ + _ at he
  have hgap : model r J M h - model r J M v ≤ ‖g‖ * ‖v-h‖ - M/2 * ‖v-h‖^2 := by
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hgap hM.le
  apply (mul_le_mul_iff_right₀ hM).mp
  nlinarith [sq_nonneg (‖g‖ - M * ‖v-h‖)]

omit [CompleteSpace E] [CompleteSpace Y] in

theorem projected_norms {V U : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup U] [NormedSpace ℝ U]
    (Q : V →ₗᵢ[ℝ] E) (P : U →ₗᵢ[ℝ] Y) (J : E →L[ℝ] Y) (B : V →ₗ[ℝ] U)
    (b : U) (r : Y) (hr : P b = r) (hJB : ∀ y, J (Q y) = P (B y)) (y : V) :
    ‖r + J (Q y)‖ = ‖b + B y‖ ∧ ‖Q y‖ = ‖y‖ := by
  rw [← hr, hJB, ← map_add]
  exact ⟨P.norm_map _, Q.norm_map _⟩

omit [CompleteSpace E] [CompleteSpace Y] in

theorem sketch_form (J : E →L[ℝ] Y) (S : Y →L[ℝ] W) {η : ℝ} (hη : 0 ≤ η)
    (embed : ∀ v, (1-η) * ‖J v‖^2 ≤ ‖S (J v)‖^2 ∧ ‖S (J v)‖^2 ≤ (1+η) * ‖J v‖^2)
    {t : ℝ} (ht : 0 ≤ t) (v : E) :
    (1-η) * (‖J v‖^2 + t * ‖v‖^2) ≤ ‖S (J v)‖^2 + t * ‖v‖^2 ∧
    ‖S (J v)‖^2 + t * ‖v‖^2 ≤ (1+η) * (‖J v‖^2 + t * ‖v‖^2) := by
  obtain ⟨lo, hi⟩ := embed v
  constructor <;> nlinarith [mul_nonneg (mul_nonneg hη ht) (sq_nonneg ‖v‖)]

theorem sketch_eigenvalue {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [CompleteSpace Z] (J : E →L[ℝ] Y) (S : Y →L[ℝ] W) (P : Z →L[ℝ] E)
    {η t ν : ℝ} (hη : 0 ≤ η) (hη' : η < 1) (ht : 0 ≤ t)
    (embed : ∀ v, (1-η) * ‖J v‖^2 ≤ ‖S (J v)‖^2 ∧ ‖S (J v)‖^2 ≤ (1+η) * ‖J v‖^2)
    (normalize : ∀ v, ‖S (J (P v))‖^2 + t * ‖P v‖^2 = ‖v‖^2)
    {w : Z} (hw : w ≠ 0) (eigen : P.adjoint (J.adjoint (J (P w)) + t • P w) = ν • w) :
    1 / (1+η) ≤ ν ∧ ν ≤ 1 / (1-η) := by
  have he := congrArg (fun z : Z ↦ ⟪z, w⟫) eigen
  simp only [ContinuousLinearMap.adjoint_inner_left, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq] at he
  obtain ⟨lo, hi⟩ := sketch_form J S hη embed ht (P w)
  rw [normalize, he] at lo hi
  have hp : 0 < ‖w‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
  constructor
  · apply (div_le_iff₀ (by linarith : 0 < 1 + η)).2
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [hi]
  · apply (le_div_iff₀ (by linarith : 0 < 1 - η)).2
    apply (mul_le_mul_iff_left₀ hp).mp
    nlinarith only [lo]

end
end GaussNewtonJMLR.Implementation
