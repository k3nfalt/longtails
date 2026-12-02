import LongTails.Setups.UndampedGaussNewtonCycle

namespace LongTails.Setups.UndampedGaussNewtonCycleHardness

open OracleTemplate

structure BudgetParams where
  ε : ℝ
  K : ℕ

abbrev spec : Setup where
  Params := BudgetParams
  Public := UndampedGaussNewtonCycle.spec.Public
  Instance := UndampedGaussNewtonCycle.spec.Instance
  Query := UndampedGaussNewtonCycle.spec.Query
  Reply := UndampedGaussNewtonCycle.spec.Reply
  Output := UndampedGaussNewtonCycle.spec.Output
  publicInput p := p.ε
  valid p := UndampedGaussNewtonCycle.spec.valid p.ε
  admissible p := UndampedGaussNewtonCycle.spec.admissible p.ε
  successful p := UndampedGaussNewtonCycle.spec.successful p.ε
  allowedAlgorithm := UndampedGaussNewtonCycle.spec.allowedAlgorithm

end LongTails.Setups.UndampedGaussNewtonCycleHardness
