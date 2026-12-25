import LongTails.Setups.StrongGrowthConfidence

namespace LongTails.Setups.HighDimensionalStrongGrowthConfidence

abbrev spec : OracleTemplate.Setup :=
  { StrongGrowthConfidence.spec with
    valid := fun q => 0 < q.L ∧ 0 ≤ q.B ∧ 0 < q.ε ∧ 0 < q.δ ∧ q.δ ≤ 1 / 16 ∧
      2 ^ 26 * q.ε ^ 2 ≤ q.L * q.Δ ∧
      2 ^ 40 * (1 + q.L * q.Δ * (1 + q.B) / q.ε ^ 2) ^ 4 ≤ (q.d : ℝ) }

end LongTails.Setups.HighDimensionalStrongGrowthConfidence
