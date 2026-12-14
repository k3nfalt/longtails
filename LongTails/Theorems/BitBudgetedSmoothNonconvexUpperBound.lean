import LongTails.Setups.BitBudgetedSmoothNonconvex
import LongTails.Proofs.BitBudgetQuantizedGd

open OracleTemplate LongTails.Setups.BitBudgetedSmoothNonconvex

namespace LongTails.Theorems.BitBudgetedSmoothNonconvexUpperBound

noncomputable def budget : (let S := LongTails.Setups.BitBudgetedSmoothNonconvex.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ => ⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊

theorem result : Convergence LongTails.Setups.BitBudgetedSmoothNonconvex.spec budget := by
  refine ⟨LongTails.Algorithms.QuantizedGd.quantizedGd, ?_, fun _ _ => trivial⟩
  intro p hp f O hO
  exact LongTails.Proofs.BitBudgetQuantizedGd.upper_bound p hp f O hO

end LongTails.Theorems.BitBudgetedSmoothNonconvexUpperBound
