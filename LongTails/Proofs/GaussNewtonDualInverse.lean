import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic

open scoped RealInnerProductSpace

namespace LongTails.Proofs.GaussNewtonDualInverse

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

lemma dual_preimage (A : E →L[ℝ] Y) {σ : ℝ} (hσ : 0 < σ)
    (hA : ∀ y : Y, σ*‖y‖ ≤ ‖A.adjoint y‖) (r : Y) :
    ∃ v : E, A v = r ∧ ‖v‖ ≤ ‖r‖/σ := by
  let B : Y →L[ℝ] Y →L[ℝ] ℝ := (innerSL ℝ).comp (A.comp A.adjoint)
  have hB : IsCoercive B := by
    refine ⟨σ^2,sq_pos_of_pos hσ,?_⟩
    intro y
    have hh := (sq_le_sq₀ (by positivity : 0 ≤ σ*‖y‖) (norm_nonneg _)).mpr (hA y)
    change σ^2*‖y‖*‖y‖ ≤ ⟪A (A.adjoint y),y⟫
    rw [← ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_self_eq_norm_sq]
    nlinarith [hh]
  let T := hB.continuousLinearEquivOfBilin
  let z := T.symm r
  have hz : A (A.adjoint z) = r := by
    apply ext_inner_right ℝ
    intro y
    have hh := hB.continuousLinearEquivOfBilin_apply z y
    change ⟪T z,y⟫ = ⟪A (A.adjoint z),y⟫ at hh
    have hT : T z = r := T.apply_symm_apply r
    rw [hT] at hh
    exact hh.symm
  refine ⟨A.adjoint z,hz,?_⟩
  have henergy : ‖A.adjoint z‖^2 ≤ ‖r‖*‖z‖ := by
    calc
      ‖A.adjoint z‖^2 = ⟪A (A.adjoint z),z⟫ := by
        rw [← ContinuousLinearMap.adjoint_inner_right,real_inner_self_eq_norm_sq]
      _ = ⟪r,z⟫ := by rw [hz]
      _ ≤ ‖r‖*‖z‖ := real_inner_le_norm _ _
  have hbound := hA z
  by_cases hv : A.adjoint z = 0
  · rw [hv,norm_zero]
    positivity
  · have hv0 := norm_pos_iff.mpr hv
    apply (le_div_iff₀ hσ).mpr
    have henergy' := mul_le_mul_of_nonneg_left henergy hσ.le
    have hbound' := mul_le_mul_of_nonneg_left hbound (norm_nonneg r)
    have hproduct : (‖A.adjoint z‖*σ)*‖A.adjoint z‖ ≤ ‖r‖*‖A.adjoint z‖ := by
      nlinarith
    apply (mul_le_mul_iff_right₀ hv0).mp
    nlinarith [hproduct]

end LongTails.Proofs.GaussNewtonDualInverse
