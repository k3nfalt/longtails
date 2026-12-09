import LongTails.Proofs.GaussNewton.SpectralStep
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

open scoped RealInnerProductSpace
namespace GaussNewtonJMLR.Affine
open GaussNewtonJMLR.Spectral
noncomputable section
variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
variable {ι : Type*} [Fintype ι] {J : E →L[ℝ] Y} (D : Diagonalization J ι)

theorem gram_form (y : Y) : ‖J.adjoint y‖^2 = ∑ i, D.value i * (D.basis.repr y i)^2 := by
  have h := D.basis.sum_inner_mul_inner (J (J.adjoint y)) y
  rw [← J.adjoint_inner_right, real_inner_self_eq_norm_sq] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_comm, ← D.basis.repr_apply_apply, ← D.basis.repr_apply_apply, D.gram]
  ring

theorem null_coord (v : E) (i : ι) (hi : D.value i = 0) : D.basis.repr (J v) i = 0 := by
  have h := D.gram (D.basis i) i
  rw [hi,zero_mul,D.basis.repr_apply_apply,← J.adjoint_inner_left,real_inner_self_eq_norm_sq] at h
  have hz : J.adjoint (D.basis i) = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  rw [D.basis.repr_apply_apply,← J.adjoint_inner_left,hz,inner_zero_left]

theorem consistent_linear_PL (hJ : J ≠ 0) :
    ∃ i : ι, 0 < D.value i ∧ (∀ j, 0 < D.value j → D.value i ≤ D.value j) ∧
    ∀ (b : Y) (z x : E), J z = b → D.value i * ‖J x - b‖^2 ≤ ‖J.adjoint (J x-b)‖^2 := by
  classical
  let s := Finset.univ.filter (fun i ↦ 0 < D.value i)
  have hs : s.Nonempty := by
    by_contra hn
    apply hJ
    apply ContinuousLinearMap.ext
    intro v
    apply D.basis.repr.injective
    ext i
    have hdi : D.value i = 0 := le_antisymm (le_of_not_gt fun hi ↦ hn
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩) (D.nonneg i)
    simpa using null_coord D v i hdi
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image s D.value hs
  have low (j : ι) (hj : 0 < D.value j) := hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
  refine ⟨i,(Finset.mem_filter.mp hi).2,low,?_⟩
  rintro b z x rfl
  rw [← map_sub,gram_form D,← D.basis.repr.norm_map (J (x-z)),EuclideanSpace.real_norm_sq_eq,
    Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  obtain zero | pos := (D.nonneg j).eq_or_lt
  · rw [null_coord D (x-z) j zero.symm]; simp
  · exact mul_le_mul_of_nonneg_right (low j pos) (sq_nonneg _)

theorem dimension_of_nondegeneracy [FiniteDimensional ℝ E] {μ : ℝ} (hμ : 0 < μ)
    (h : ∀ y, μ * ‖y‖^2 ≤ ‖J.adjoint y‖^2) :
    Module.finrank ℝ Y ≤ Module.finrank ℝ E := by
  apply LinearMap.finrank_le_finrank_of_injective (f := J.adjoint.toLinearMap)
  intro v w he
  have hv : J.adjoint (v-w) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr he
  have hz := h (v-w)
  rw [hv,norm_zero,zero_pow (by decide : 2 ≠ 0)] at hz
  have hn : ‖v-w‖ = 0 := by
    by_contra hn
    exact (mul_pos hμ (sq_pos_of_ne_zero hn)).not_ge hz
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

end
end GaussNewtonJMLR.Affine
