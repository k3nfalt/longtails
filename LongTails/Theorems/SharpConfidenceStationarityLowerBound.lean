import LongTails.Setups.HighDimensionalHighProbabilityStationarity
import LongTails.Proofs.StationarityCornerLower
import LongTails.TemplateLowerBound

namespace LongTails.Theorems.SharpConfidenceStationarityLowerBound

open OracleTemplate

noncomputable def budget :
    (let S := LongTails.Setups.HighDimensionalHighProbabilityStationarity.spec
     S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  let V := q.L * q.Δ
  let ℓ := Real.log (1 / (4 * q.δ))
  ⌊max ((V * (1 + q.σ ^ 2 / q.ε ^ 2) + q.σ ^ 2 * ℓ) / (2 ^ 54 * q.ε ^ 2))
    (Real.sqrt V * ℓ / (128 * q.ε * Real.log (1 + V / q.σ ^ 2)))⌋₊ + 1

theorem result :
    NonConvergence LongTails.Setups.HighDimensionalHighProbabilityStationarity.spec budget :=
  LongTails.Proofs.StationarityCornerLower.lower

end LongTails.Theorems.SharpConfidenceStationarityLowerBound
