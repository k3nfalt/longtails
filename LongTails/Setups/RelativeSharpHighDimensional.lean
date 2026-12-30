import LongTails.Setups.RelativeSharp

namespace LongTails.Setups.RelativeSharpHighDimensional

open OracleTemplate

abbrev spec : Setup := { RelativeSharp.spec with
  valid := fun p =>
    let β := p.μ / p.L - p.α
    let n := ⌊Real.log (p.D / p.ε) / (1024 * β ^ 2)⌋₊ + 1
    RelativeSharp.spec.valid p ∧ p.μ / p.L ≤ 1 / 64 ∧ 16 * p.ε ≤ p.D ∧
      n * ⌈4096 * (n + 1 : ℝ) ^ 2 * (p.D / (p.ε * β ^ 3)) ^ 2⌉₊ ≤ p.d }

end LongTails.Setups.RelativeSharpHighDimensional
