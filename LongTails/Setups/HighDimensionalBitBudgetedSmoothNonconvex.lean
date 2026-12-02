import LongTails.Setups.BitBudgetedSmoothNonconvex
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log

open OracleTemplate

namespace LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex

open LongTails.Setups.BitBudgetedSmoothNonconvex

abbrev spec : Setup := { BitBudgetedSmoothNonconvex.spec with
  valid := fun (p : BitBudgetedSmoothNonconvex.Params) =>
    BitBudgetedSmoothNonconvex.spec.valid p ∧ 2 ^ 72 * p.ε ^ 2 ≤ p.L * p.Δ ∧
    1024 * ⌊p.L * p.Δ / (2 ^ 65 * p.ε ^ 2)⌋₊ * (Nat.log 2 p.d + 2) ≤ p.d }

end LongTails.Setups.HighDimensionalBitBudgetedSmoothNonconvex
