import LongTails.Proofs.GaussNewton.Implementation
import LongTails.Proofs.GaussNewton.SpectralStep

open scoped RealInnerProductSpace
open GaussNewtonJMLR.Spectral
namespace GaussNewtonJMLR.Implementation
noncomputable section
variable {E Y W ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
variable {A : E →L[ℝ] W} (D : Diagonalization A.adjoint ι)

def preconditioner (t : ℝ) : EuclideanSpace ℝ ι →L[ℝ] E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun w ↦ D.basis.repr.symm (WithLp.toLp 2 (fun i ↦ w i / Real.sqrt (D.value i+t)))
      map_add' := by
        intro x y; rw [← map_add]; congr 1; ext; simp [add_div]
      map_smul' := by
        intro c x; rw [RingHom.id_apply, ← map_smul]; congr 1; ext; simp [mul_div_assoc] }

theorem preconditioner_coord (t : ℝ) (w : EuclideanSpace ℝ ι) (i : ι) :
    D.basis.repr (preconditioner D t w) i = w i / Real.sqrt (D.value i+t) := by
  change D.basis.repr (D.basis.repr.symm _) i = _
  simp

theorem normal_form (v : E) : ‖A v‖^2 = ∑ i, D.value i * (D.basis.repr v i)^2 := by
  have h := D.basis.sum_inner_mul_inner (A.adjoint (A v)) v
  rw [A.adjoint_inner_left, real_inner_self_eq_norm_sq] at h
  rw [← h]
  apply Finset.sum_congr rfl
  intro i _
  have g := D.gram v i
  rw [ContinuousLinearMap.adjoint_adjoint] at g
  rw [real_inner_comm, ← D.basis.repr_apply_apply, ← D.basis.repr_apply_apply, g]
  ring

theorem normalizes_of_positive_modes {t : ℝ} (ht : ∀ i, 0 < D.value i+t) (w : EuclideanSpace ℝ ι) :
    ‖A (preconditioner D t w)‖^2 + t * ‖preconditioner D t w‖^2 = ‖w‖^2 := by
  rw [normal_form D, ← D.basis.repr.norm_map (preconditioner D t w),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hp := ht i
  rw [preconditioner_coord, ← add_mul, div_pow, Real.sq_sqrt hp.le]
  field_simp

theorem preconditioner_normalizes {t : ℝ} (ht : 0 < t) (w : EuclideanSpace ℝ ι) :
    ‖A (preconditioner D t w)‖^2 + t * ‖preconditioner D t w‖^2 = ‖w‖^2 :=
  normalizes_of_positive_modes D (fun i ↦ add_pos_of_nonneg_of_pos (D.nonneg i) ht) w

theorem positive_mode_of_injective (hA : Function.Injective A) (i : ι) : 0 < D.value i := by
  have h := D.gram (D.basis i) i
  rw [ContinuousLinearMap.adjoint_adjoint, D.basis.repr_apply_apply, A.adjoint_inner_right,
    real_inner_self_eq_norm_sq] at h
  have hv : A (D.basis i) ≠ 0 := fun he ↦ (D.basis.orthonormal.ne_zero i)
    (hA (he.trans A.map_zero.symm))
  rw [D.basis.repr_apply_apply,real_inner_self_eq_norm_sq,D.basis.orthonormal.norm_eq_one,
    one_pow,mul_one] at h
  exact h ▸ sq_pos_of_pos (norm_pos_iff.mpr hv)

theorem all_shift_spectrum [FiniteDimensional ℝ E] (J : E →L[ℝ] Y) (S : Y →L[ℝ] W)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (embed : ∀ v, (1-η)*‖J v‖^2 ≤ ‖S (J v)‖^2 ∧ ‖S (J v)‖^2 ≤ (1+η)*‖J v‖^2)
    {t ν : ℝ} (ht : 0 < t)
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hw : w ≠ 0)
    (eig : let P := preconditioner (decompose (S.comp J).adjoint) t
      P.adjoint (J.adjoint (J (P w)) + t • P w) = ν • w) :
    1 / (1+η) ≤ ν ∧ ν ≤ 1 / (1-η) :=
  sketch_eigenvalue J S _ hη hη' ht.le embed
    (preconditioner_normalizes (decompose (S.comp J).adjoint) ht) hw eig

theorem zero_shift_spectrum [FiniteDimensional ℝ E] (J : E →L[ℝ] Y) (S : Y →L[ℝ] W)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η < 1)
    (embed : ∀ v, (1-η)*‖J v‖^2 ≤ ‖S (J v)‖^2 ∧ ‖S (J v)‖^2 ≤ (1+η)*‖J v‖^2)
    (rank : Function.Injective (S.comp J)) {ν : ℝ}
    (w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hw : w ≠ 0)
    (eig : let P := preconditioner (decompose (S.comp J).adjoint) 0
      P.adjoint (J.adjoint (J (P w))) = ν • w) :
    1 / (1+η) ≤ ν ∧ ν ≤ 1 / (1-η) := by
  let D := decompose (S.comp J).adjoint
  apply sketch_eigenvalue J S (preconditioner D 0) hη hη' (t := 0) le_rfl embed _ hw
  · simpa using eig
  · exact normalizes_of_positive_modes D (fun i ↦ by simpa using positive_mode_of_injective D rank i)

end
end GaussNewtonJMLR.Implementation
