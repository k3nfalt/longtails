import LongTails.Definitions.GaussNewtonNormalSolve
import LongTails.Proofs.GaussNewtonDualInverse
import LongTails.Proofs.InnerQuadraticModelEmbedding

open Set
open scoped RealInnerProductSpace

noncomputable section

namespace LongTails.Proofs.GaussNewtonWoodbury

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma normal_solve (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (b : E) :
    normal A lam (solve A hlam b) = b := by
  rw [← normalEquiv_apply A hlam]
  exact (normalEquiv A hlam).apply_symm_apply b

lemma normal_injective (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) :
    Function.Injective (normal A lam) := by
  intro x y h
  apply (normalEquiv A hlam).injective
  simpa only [normalEquiv_apply] using h

lemma dual_equation (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y) :
    A (A.adjoint (solve A.adjoint hlam r)) + lam • solve A.adjoint hlam r = r := by
  simpa using normal_solve A.adjoint hlam r

lemma push_through (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y) :
    solve A hlam (A.adjoint r) = A.adjoint (solve A.adjoint hlam r) := by
  apply normal_injective A hlam
  rw [normal_solve, normal_apply]
  have h := congrArg A.adjoint (dual_equation A hlam r)
  simpa using h.symm

lemma woodbury (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (b : E) :
    solve A hlam b = lam⁻¹ • (b - A.adjoint (solve A.adjoint hlam (A b))) := by
  apply normal_injective A hlam
  rw [normal_solve, map_smul, map_sub, normal_apply, normal_apply]
  have hd := congrArg A.adjoint (dual_equation A hlam (A b))
  simp only [map_add, map_smul] at hd
  have hs : A.adjoint (A b) - A.adjoint (A (A.adjoint (solve A.adjoint hlam (A b)))) =
      lam • A.adjoint (solve A.adjoint hlam (A b)) := by
    rw [← hd]
    abel
  have he : A.adjoint (A b) + lam • b -
      (A.adjoint (A (A.adjoint (solve A.adjoint hlam (A b)))) +
        lam • A.adjoint (solve A.adjoint hlam (A b))) = lam • b := by
    rw [← hs]
    abel
  rw [he, smul_smul, inv_mul_cancel₀ hlam.ne', one_smul]

lemma step_normal (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y) :
    A.adjoint (r + A (step A hlam r)) + lam • step A hlam r = 0 := by
  have h := congrArg A.adjoint (dual_equation A hlam r)
  simp only [map_add, map_smul] at h
  simp only [step, map_add, map_neg, smul_neg]
  rw [← h]
  abel

lemma step_primal_formula (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y) :
    step A hlam r = -solve A hlam (A.adjoint r) := by
  rw [push_through]
  rfl

lemma step_minimum (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y) :
    IsMinOn (fun v ↦ ‖r + A v‖ ^ 2 / 2 + lam / 2 * ‖v‖ ^ 2) univ
      (step A hlam r) :=
  InnerQuadraticModelEmbedding.quadratic_minimum r A hlam.le _ (step_normal A hlam r)

lemma step_unique (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y) (v : E)
    (hv : IsMinOn (fun z ↦ ‖r + A z‖ ^ 2 / 2 + lam / 2 * ‖z‖ ^ 2) univ v) :
    v = step A hlam r :=
  InnerQuadraticModelEmbedding.quadratic_unique r A hlam _ v (step_normal A hlam r) hv

lemma step_zero_residual (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) :
    step A hlam 0 = 0 := by
  simp [step, solve]

lemma step_norm_model (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y)
    (hr : r ≠ 0) :
    IsMinOn (fun v ↦ ‖r + A v‖ + (lam / ‖r + A (step A hlam r)‖) / 2 * ‖v‖ ^ 2)
      univ (step A hlam r) := by
  apply InnerQuadraticModelEmbedding.norm_model_minimum r A hlam _
  · exact InnerQuadraticModelEmbedding.linearized_residual_nonzero r A hlam hr _
      (step_normal A hlam r)
  · exact step_normal A hlam r

lemma step_norm_unique (A : E →L[ℝ] Y) {lam : ℝ} (hlam : 0 < lam) (r : Y)
    (hr : r ≠ 0) (v : E)
    (hv : IsMinOn (fun z ↦ ‖r + A z‖ +
      (lam / ‖r + A (step A hlam r)‖) / 2 * ‖z‖ ^ 2) univ v) :
    v = step A hlam r := by
  apply InnerQuadraticModelEmbedding.norm_model_unique r A hlam _ v _
    (step_normal A hlam r) hv
  exact InnerQuadraticModelEmbedding.linearized_residual_nonzero r A hlam hr _
    (step_normal A hlam r)

lemma dense_count_min (m n : ℕ) :
    min (m * n ^ 2 + n ^ 3) (n * m ^ 2 + m ^ 3) =
      m * n * min m n + (min m n) ^ 3 := by
  by_cases h : m ≤ n
  · rw [min_eq_left h, min_eq_right]
    · ring
    · apply add_le_add
      · nlinarith [Nat.mul_le_mul_left (m * n) h]
      · exact Nat.pow_le_pow_left h 3
  · have h' : n ≤ m := le_of_not_ge h
    rw [min_eq_right h', min_eq_left]
    · ring
    · apply add_le_add
      · nlinarith [Nat.mul_le_mul_left (m * n) h']
      · exact Nat.pow_le_pow_left h' 3

end LongTails.Proofs.GaussNewtonWoodbury
