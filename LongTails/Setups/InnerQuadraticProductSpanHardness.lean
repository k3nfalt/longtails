import LongTails.Setups.InnerQuadraticProductSpan

namespace LongTails.Setups.InnerQuadraticProductSpanHardness

open OracleTemplate

abbrev spec : Setup where
  __ := InnerQuadraticProductSpan.spec
  valid p := InnerQuadraticProductSpan.spec.valid p ∧ 2 ≤ p.dimension ∧ p.accuracy < 3 / 16

end LongTails.Setups.InnerQuadraticProductSpanHardness
