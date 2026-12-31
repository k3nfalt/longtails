import Mathlib.Analysis.InnerProductSpace.ProdL2
import LongTails.Proofs.PowerMarginRankTrace

namespace LongTails.Proofs.PowerMarginDilation

open Real Finset PowerMarginSpectral PowerMarginRankTrace
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def swap (u v : E) : E →ₗ[ℝ] E :=
  (innerₛₗ ℝ u).smulRight v + (innerₛₗ ℝ v).smulRight u

lemma act (u v x : E) : swap u v x = ⟪u,x⟫ • v + ⟪v,x⟫ • u := rfl

lemma symmetric (u v : E) : (swap u v).IsSymmetric := by
  intro x y
  rw [act,act,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_left,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm v x,real_inner_comm u x]
  ring

variable {u v : E}

lemma twice (h : ⟪u,v⟫ = 0) (x : E) :
    swap u v (swap u v x) = (⟪v,x⟫ * ‖u‖^2) • v + (⟪u,x⟫ * ‖v‖^2) • u := by
  have h' : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans h
  simp only [act,inner_add_right,real_inner_smul_right,h,h',real_inner_self_eq_norm_sq,
    mul_zero,zero_add,add_zero]

lemma cube (h : ⟪u,v⟫ = 0) (x : E) :
    swap u v (swap u v (swap u v x)) = (‖u‖*‖v‖)^2 • swap u v x := by
  have h' : ⟪v,u⟫ = 0 := (real_inner_comm _ _).trans h
  rw [twice h]
  simp only [act,inner_add_right,real_inner_smul_right,h,h',real_inner_self_eq_norm_sq,
    mul_zero,zero_add,add_zero,smul_add,smul_smul]
  congr 2 <;> ring

lemma form (h : ⟪u,v⟫ = 0) (x : E) :
    ⟪x,swap u v x⟫ = 2*⟪u,x⟫*⟪v,x⟫ ∧
    ‖swap u v x‖^2 = ‖u‖^2*⟪v,x⟫^2 + ‖v‖^2*⟪u,x⟫^2 := by
  constructor
  · rw [act,inner_add_right,real_inner_smul_right,real_inner_smul_right,
      real_inner_comm v x,real_inner_comm u x]
    ring
  rw [← real_inner_self_eq_norm_sq, symmetric u v,twice h,inner_add_right,
    real_inner_smul_right,real_inner_smul_right,real_inner_comm v x,real_inner_comm u x]
  ring

variable [FiniteDimensional ℝ E]

lemma rank (u v : E) : Module.finrank ℝ (LinearMap.range (swap u v)) ≤ 2 := by
  classical
  let S : Set E := {u,v}
  have hs : LinearMap.range (swap u v) ≤ Submodule.span ℝ S := by
    rintro y ⟨x,rfl⟩
    rw [act]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp [S])))
  refine ((Submodule.finrank_mono hs).trans (finrank_span_le_card S)).trans ?_
  simp only [S,Set.toFinset_insert,Set.toFinset_singleton]
  exact (card_insert_le _ _).trans (by simp)

variable {A : E →ₗ[ℝ] E}

lemma guard (ha : A.IsSymmetric) {L : ℝ}
    (ht : 1 + excess A ha + Module.finrank ℝ (LinearMap.range A) ≤ exp L)
    (x : E) : ⟪x,A x⟫ ≤ L*‖x‖^2 := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := by
    unfold y
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
      inv_mul_cancel₀ hn.ne']
  have he := exp_le_exp.mp ((envelope ha hy).trans ht)
  unfold y at he
  rw [map_smul,real_inner_smul_left,real_inner_smul_right] at he
  field_simp at he
  linarith

end LongTails.Proofs.PowerMarginDilation
