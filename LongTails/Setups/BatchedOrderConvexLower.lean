import LongTails.Setups.BatchedOrderConvex

open OracleTemplate

namespace LongTails.Setups.BatchedOrderConvexLower

structure Params extends model : BatchedOrderConvex.Params where
  N : ℕ

noncomputable def spec : Setup :=
  { BatchedOrderConvex.spec with
    Params := Params
    publicInput := Params.model
    valid := fun p => BatchedOrderConvex.regular p.model ∧
      p.δ ≤ 1 / 8 ∧ 64 * p.ε ≤ min p.L p.G * p.R
    admissible := fun p => BatchedOrderConvex.admissible p.model
    successful := fun p => BatchedOrderConvex.spec.successful p.model }

end LongTails.Setups.BatchedOrderConvexLower
