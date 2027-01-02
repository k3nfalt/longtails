import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.InnerProductSpace.Basic

open LongTails.Proofs.SeparableLogisticFiring
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSimplexFrame

variable {n r : ℕ}

noncomputable def base (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

lemma base_inner (i j : Fin n) : ⟪base i,base j⟫ = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [base,EuclideanSpace.inner_single_left, h]

end LongTails.Proofs.SeparableLogisticSimplexFrame
