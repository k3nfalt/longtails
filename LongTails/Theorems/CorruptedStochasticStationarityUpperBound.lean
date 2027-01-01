import LongTails.Setups.CorruptedStochasticStationarity
import LongTails.Proofs.CorruptionClippedUpper

namespace LongTails.Theorems.CorruptedStochasticStationarityUpperBound

open OracleTemplate

noncomputable def budget :
    (let S := LongTails.Setups.CorruptedStochasticStationarity.spec
     S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  let S := 1 + q.L * q.Δ / q.ε ^ 2
  let v := q.σ ^ 2 / q.ε ^ 2
  ⌈2 ^ 42 * (S * (1 + v) + q.k * (Real.sqrt S + v))⌉₊

theorem result :
    Convergence LongTails.Setups.CorruptedStochasticStationarity.spec budget :=
  LongTails.Proofs.CorruptionClippedSearch.upper

end LongTails.Theorems.CorruptedStochasticStationarityUpperBound
