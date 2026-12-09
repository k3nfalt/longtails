import LongTails.Algorithms.SeparableLogisticBinomialRate
import LongTails.Algorithms.SeparableLogisticLossGD

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD

namespace LongTails.Algorithms.LogisticTargetLoss

noncomputable def lowStep (p : Params) : ℝ :=
  if Real.log 2 - p.ε ≤ 1/32 then 1/(8*p.R^2) else standardRate p

noncomputable def sampleStep (p : Params) : ℝ :=
  let m := min (1/2) ((p.n : ℝ)*p.ε/2)
  let g := p.γ/(2*p.R)
  scale g m p.n (count g m p.n p.n)*(p.n : ℝ)/p.R^2

end LongTails.Algorithms.LogisticTargetLoss
