import LongTails.Setups.SeparableLogisticLossSGD

namespace LongTails.Algorithms.SeparableLogisticSGD

open LongTails.Setups.SeparableLogisticLossSGD OracleTemplate

noncomputable def horizon (p : Params) : ℕ :=
  let κ := (p.R / p.γ) ^ 2
  let ρ := Real.log (8 / p.ε)
  let B := 32 * κ * ρ ^ 2 / p.ε
  ⌈B * (1 + Real.log B)⌉₊

noncomputable def stepSize (p : Params) : ℝ :=
  1 / (p.R ^ 2 * (1 + Real.log (horizon p)))

noncomputable def lastIterate (p : Params) : Algorithm (Point p) (Point p) (Point p) :=
  sgd p (stepSize p)

end LongTails.Algorithms.SeparableLogisticSGD
