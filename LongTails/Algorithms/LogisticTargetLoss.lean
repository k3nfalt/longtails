import LongTails.Setups.LogisticTargetLoss
import LongTails.Algorithms.SeparableLogisticBinomialRate
import LongTails.Algorithms.SeparableLogisticLossGD

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.LogisticTargetLoss
open LongTails.Algorithms.SeparableLogisticLossGD

namespace LongTails.Algorithms.LogisticTargetLoss

noncomputable def stepSize (row : Regime) (p : Params) : ℝ :=
  match row with
  | .low =>
    if Real.log 2 - p.ε ≤ 1/32 then 1/(8*p.R^2) else standardRate p
  | .rank | .fewRank => SeparableLogisticBinomialRate.rate p
  | .fewSamples =>
    let m := min (1/2) ((p.n : ℝ)*p.ε/2)
    let g := p.γ/(2*p.R)
    scale g m p.n (count g m p.n p.n)*(p.n : ℝ)/p.R^2
  | .middle | .cubic | .large | .fewLarge => standardRate p

noncomputable def algorithm (row : Regime) (p : Params) := gd p (stepSize row p)

end LongTails.Algorithms.LogisticTargetLoss
