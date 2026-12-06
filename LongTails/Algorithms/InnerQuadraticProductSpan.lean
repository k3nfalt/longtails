import LongTails.Setups.InnerQuadraticProductSpan

noncomputable section

namespace LongTails.Algorithms.InnerQuadraticProductSpan

open OracleTemplate LongTails.Setups.InnerQuadraticProductSpan LongTails.QuadraticProductOracle

def powerMethod (d : ℕ) : Algorithm (Vec d) (Vec d) (Vec d) where
  State := Vec d
  initial _ := rhs d
  query v := (0, v)
  update _ reply := reply
  output v := v

end LongTails.Algorithms.InnerQuadraticProductSpan
