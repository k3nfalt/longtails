import LongTails.Setups.HighProbabilityStationarity
import LongTails.Proofs.StationarityCornerUpper

namespace LongTails.Theorems.SharpConfidenceStationarityUpperBound

open OracleTemplate

noncomputable def budget :
    (let S := LongTails.Setups.HighProbabilityStationarity.spec
     S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  let G := Real.sqrt (q.L * q.Δ) + q.ε
  let ℓ := Real.log (16 / q.δ)
  ⌈2 ^ 73 * ((1 + q.σ ^ 2 / q.ε ^ 2) * (q.L * q.Δ / q.ε ^ 2 + ℓ * Real.log (2 + ℓ) ^ 3) +
    G * ℓ / (q.ε * Real.log (1 + G / q.σ)))⌉₊

theorem result : Convergence LongTails.Setups.HighProbabilityStationarity.spec budget := by
  convert LongTails.Proofs.StationarityCornerUpper.convergence using 1
  funext q i
  simp only [budget, LongTails.Algorithms.ConfidenceStationarity.gain,
    LongTails.Algorithms.HighProbabilityStationarity.confidence,
    LongTails.Algorithms.HighProbabilityStationarity.gradientScale]
  congr 3
  ring

end LongTails.Theorems.SharpConfidenceStationarityUpperBound
