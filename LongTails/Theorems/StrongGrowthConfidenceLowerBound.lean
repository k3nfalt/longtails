import LongTails.Setups.HighDimensionalStrongGrowthConfidence
import LongTails.Proofs.StrongGrowthLower
import LongTails.TemplateLowerBound

namespace LongTails.Theorems.StrongGrowthConfidenceLowerBound

open OracleTemplate

noncomputable def budget :
    (let S := LongTails.Setups.HighDimensionalStrongGrowthConfidence.spec
     S.Params → Fin S.numOracles → ℕ) := fun q _ =>
  let T := q.L * q.Δ / q.ε ^ 2
  ⌊max ((1 + q.B) * T / 2 ^ 53)
    (Real.sqrt T * Real.log (1 / (4 * q.δ)) / (2 ^ 14 * Real.log (1 + 1 / q.B)))⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.HighDimensionalStrongGrowthConfidence.spec budget :=
  LongTails.Proofs.StrongGrowthLower.lower

end LongTails.Theorems.StrongGrowthConfidenceLowerBound
