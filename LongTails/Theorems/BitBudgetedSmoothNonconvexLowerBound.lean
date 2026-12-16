import LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex
import LongTails.Proofs.BitBudgetLowerBound

open OracleTemplate LongTails.Setups.BitBudgetedSmoothNonconvex

namespace LongTails.Theorems.BitBudgetedSmoothNonconvexLowerBound

noncomputable def budget : (let S := LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ => ⌊(1 + p.d / p.B) * p.L * p.Δ / (2 ^ 72 * p.ε ^ 2)⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.lt_succ_iff] at hb
  have heq : b = fun _ => b 0 := by funext i; rw [Subsingleton.elim i 0]
  rw [heq]
  exact LongTails.Proofs.BitBudgetLowerBound.exists_failure p hp A (b 0) (hb 0)

end LongTails.Theorems.BitBudgetedSmoothNonconvexLowerBound
