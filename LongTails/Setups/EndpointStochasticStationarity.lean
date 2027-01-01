import LongTails.Setups.CorruptedStochasticStationarity

namespace LongTails.Setups.EndpointStochasticStationarity

open OracleTemplate

noncomputable abbrev spec : Setup := { CorruptedStochasticStationarity.spec with
  admissible := fun q f O => CorruptedStochasticStationarity.spec.admissible { q with k := 0 } f O ∨
    CorruptedStochasticStationarity.spec.admissible { q with σ := 0 } f O
  valid := fun q => CorruptedStochasticStationarity.spec.valid q ∧ 2 ^ 26 * q.ε ^ 2 ≤ q.L * q.Δ ∧
    2 ^ 40 * (1 + q.L * q.Δ * (1 + q.σ ^ 2 / q.ε ^ 2) / q.ε ^ 2) ^ 4 ≤ (q.d : ℝ) }
end LongTails.Setups.EndpointStochasticStationarity
