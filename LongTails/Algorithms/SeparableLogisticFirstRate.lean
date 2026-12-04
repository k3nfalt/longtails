import LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.SeparableLogisticFirstRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def limit (p : Params) : ℝ :=
  if (p.n:ℕ)≤2 then 9 else 2+2/((p.n:ℝ)-2)

noncomputable def scale (p : Params) : ℝ :=
  let n := (p.n:ℝ)
  let t := max 2 (n-1)
  ((t+n-1)^2*p.γ^2-((n-1)^2+t*(t-2))*p.R^2)/(2*t)

noncomputable def rate (p : Params) : ℝ :=
  2*(p.n:ℝ)*Real.log (1/p.ε)/scale p

end LongTails.Algorithms.SeparableLogisticFirstRate
