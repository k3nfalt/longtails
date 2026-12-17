import LongTails.Proofs.HiddenDecompositionResistance
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section

open scoped RealInnerProductSpace
open OracleTemplate.HiddenDecompositionResistance

namespace LongTails.Proofs.RelativeMonotone

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : ℕ}

structure Flag (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (N : ℕ) where
  K : ℕ → Submodule ℝ E
  mono : Monotone K
  first : K 0 = ⊥
  last : K (N+1) = ⊤

def spaces (A : E →ₗ[ℝ] E) (b : E) (N : ℕ) : Flag E N where
  K k := if k ≤ N then krylov A b k else ⊤
  mono := by
    intro i j h
    dsimp
    split_ifs <;> first | exact le_top | exact krylov_mono A b h | omega
  first := by simp [krylov]
  last := by simp

namespace Flag

variable (f : Flag E N)

def layer (i : Fin (N+1)) : E →L[ℝ] E :=
  (f.K (i.val+1)).starProjection - (f.K i.val).starProjection

lemma layer_eq (i : Fin (N+1)) (x : E) :
    f.layer i x = (f.K (i.val+1)).starProjection x - (f.K i.val).starProjection x := rfl

lemma layer_mem (i : Fin (N+1)) (x : E) : f.layer i x ∈ f.K (i.val+1) :=
  (f.K _).sub_mem (Submodule.starProjection_apply_mem _ _)
    (f.mono (Nat.le_succ i.val) (Submodule.starProjection_apply_mem _ _))

lemma layer_kill (i : Fin (N+1)) {x : E} (hx : x ∈ f.K i.val) : f.layer i x = 0 := by
  rw [layer_eq, Submodule.starProjection_eq_self_iff.mpr (f.mono (Nat.le_succ _) hx),
    Submodule.starProjection_eq_self_iff.mpr hx, sub_self]

lemma layer_self (i : Fin (N+1)) (x : E) : f.layer i (f.layer i x) = f.layer i x := by
  have h := congrArg (fun T : E →L[ℝ] E => T x)
    (Submodule.starProjection_comp_starProjection_of_le (f.mono (Nat.le_succ i.val)))
  rw [layer_eq, Submodule.starProjection_eq_self_iff.mpr (f.layer_mem i x)]
  nth_rw 2 [layer_eq]
  rw [map_sub, Submodule.starProjection_eq_self_iff.mpr
    (Submodule.starProjection_apply_mem (f.K i.val) x)]
  simp only [ContinuousLinearMap.comp_apply] at h
  rw [h, sub_self, sub_zero]

lemma layer_inner (i : Fin (N+1)) (x y : E) :
    ⟪f.layer i x, y⟫ = ⟪x, f.layer i y⟫ := by
  simp only [layer_eq, inner_sub_left, inner_sub_right, Submodule.inner_starProjection_left_eq_right]

lemma layer_sum (x : E) : ∑ i, f.layer i x = x := by
  simp only [layer_eq]
  rw [Fin.sum_univ_eq_sum_range (fun k => (f.K (k+1)).starProjection x -
    (f.K k).starProjection x), Finset.sum_range_sub (fun k => (f.K k).starProjection x)]
  simp [f.first, f.last, Submodule.starProjection_top]

lemma layer_energy (x : E) : ∑ i, ‖f.layer i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simp_rw [← real_inner_self_eq_norm_sq]
  calc
    _ = ∑ i, ⟪x, f.layer i x⟫ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [layer_inner, layer_self]
    _ = _ := by rw [← inner_sum, layer_sum]

lemma layer_bound (i : Fin (N+1)) (x : E) : ‖f.layer i x‖ ≤ ‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  exact (Finset.single_le_sum (f := fun j => ‖f.layer j x‖ ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_eq (f.layer_energy x)

end Flag
end LongTails.Proofs.RelativeMonotone
