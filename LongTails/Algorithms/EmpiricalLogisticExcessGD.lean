import LongTails.Setups.EmpiricalLogisticExcessGD
import LongTails.Algorithms.SeparableLogisticLossGD

open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.EmpiricalLogisticExcessGD

noncomputable def stepSize (p : Params) : ℝ :=
  if p.γ = 0 then 1
  else if Real.log 2 - p.ε ≤ 1 / 32 then 1 / (8 * p.R ^ 2)
  else SeparableLogisticLossGD.standardRate p

noncomputable def algorithm (p : Params) := gd p (stepSize p)

end LongTails.Algorithms.EmpiricalLogisticExcessGD
