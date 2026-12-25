import LongTails.Setups.EndpointStochasticStationarity
import LongTails.Proofs.CorruptionClippedLower
import LongTails.TemplateLowerBound

namespace LongTails.Theorems.CorruptedStochasticStationarityLowerBound

open OracleTemplate

noncomputable def budget :
    (let S := LongTails.Setups.EndpointStochasticStationarity.spec
     S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  let T := q.L * q.Δ / q.ε ^ 2
  let v := q.σ ^ 2 / q.ε ^ 2
  ⌊(T * (1 + v) + q.k * (Real.sqrt T + v)) / 2 ^ 56⌋₊ + 1

theorem result :
    NonConvergence LongTails.Setups.EndpointStochasticStationarity.spec budget :=
  LongTails.Proofs.CorruptionClippedSearch.lower

end LongTails.Theorems.CorruptedStochasticStationarityLowerBound
