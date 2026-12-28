import LongTails.Setups.RelativeGradientBits

open OracleTemplate

namespace LongTails.Setups.HighDimensionalRelativeGradientBits

open LongTails.Setups.RelativeGradientBits

abbrev spec : Setup := { RelativeGradientBits.spec with
  valid := fun (p : Params) =>
    let r := min (1 / p.ρ) (1 + (p.d : ℝ) / p.B)
    RelativeGradientBits.spec.valid p ∧ 2 ^ 120 * p.ε ^ 2 ≤ p.L * p.Δ ∧
      2048 * ⌊r * p.L * p.Δ / (2 ^ 120 * p.ε ^ 2)⌋₊ *
        (Nat.log 2 p.d + 2) ≤ p.d / 2 }

end LongTails.Setups.HighDimensionalRelativeGradientBits
