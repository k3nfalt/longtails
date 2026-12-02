import LongTails.Setups.InnerQuadraticProductSpanConditioned

namespace LongTails.Setups.InnerQuadraticProductSpanConditionedHardness

open OracleTemplate

open LongTails.Setups.InnerQuadraticProductSpanConditioned (Params spectralRatio)

structure LowerBoundParams where
  problem : Params
  T : ℕ

abbrev spec : Setup where
  Params := LowerBoundParams
  Public := InnerQuadraticProductSpanConditioned.spec.Public
  Instance := InnerQuadraticProductSpanConditioned.spec.Instance
  Query := InnerQuadraticProductSpanConditioned.spec.Query
  Reply := InnerQuadraticProductSpanConditioned.spec.Reply
  Output := InnerQuadraticProductSpanConditioned.spec.Output
  publicInput p := p.problem
  valid p := InnerQuadraticProductSpanConditioned.spec.valid p.problem ∧
    1 / 3 ≤ p.problem.q ∧ p.problem.q ^ (2 * p.T) ≤ 1 / 2 ∧
    1 + 2 * p.T ≤ p.problem.dimension ∧
    1 < Real.sqrt (spectralRatio p.problem.q) / 4 * Real.log (1 / (4 * p.problem.accuracy))
  admissible p := InnerQuadraticProductSpanConditioned.spec.admissible p.problem
  successful p := InnerQuadraticProductSpanConditioned.spec.successful p.problem
  allowedAlgorithm := InnerQuadraticProductSpanConditioned.spec.allowedAlgorithm

end LongTails.Setups.InnerQuadraticProductSpanConditionedHardness
