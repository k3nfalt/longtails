import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open scoped RealInnerProductSpace

namespace LongTails.Proofs.StartFrame

lemma frame {k m : ℕ} (h : k ≤ m) (w₀ : EuclideanSpace ℝ (Fin m)) (hw : k < m ∨ w₀ = 0) :
    ∃ ρ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m),
      ∀ i : Fin k, ρ w₀ (Fin.castLE h i) = 0 := by
  rcases hw with hk | rfl
  · let last : Fin m := ⟨m - 1, by omega⟩
    let u : EuclideanSpace ℝ (Fin m) := ‖w₀‖ • EuclideanSpace.single last (1 : ℝ)
    have hu : ‖w₀‖ = ‖u‖ := by
      rw [show u = ‖w₀‖ • EuclideanSpace.single last (1 : ℝ) from rfl, norm_smul, norm_norm]
      simp
    refine ⟨(ℝ ∙ (w₀ - u))ᗮ.reflection, fun i => ?_⟩
    rw [Submodule.reflection_sub hu]
    have hne : Fin.castLE h i ≠ last := by
      intro he
      have := congrArg Fin.val he
      simp [last] at this
      omega
    simp [u, hne]
  · exact ⟨LinearIsometryEquiv.refl ℝ _, fun i => by simp⟩

lemma aim {m : ℕ} (w₀ v : EuclideanSpace ℝ (Fin m)) (hv : ‖v‖ = 1) :
    ∃ ρ : EuclideanSpace ℝ (Fin m) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m), ρ w₀ = ‖w₀‖ • v := by
  have hu : ‖w₀‖ = ‖‖w₀‖ • v‖ := by rw [norm_smul, norm_norm, hv, mul_one]
  exact ⟨(ℝ ∙ (w₀ - ‖w₀‖ • v))ᗮ.reflection, Submodule.reflection_sub hu⟩

end LongTails.Proofs.StartFrame
