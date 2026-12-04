import LongTails.Algorithms.SeparableLogisticFourthRate

namespace LongTails.Algorithms.SeparableLogisticFourthCriticalRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def rate (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let τ:=m/2^21
  let e:=τ/(16000*n)
  let θ:=e*m/(8*n*(SeparableLogisticFourthRate.count p:ℝ))
  let B:=max (2*n/m) (4/(θ*e*m))
  B*n/p.R^2

end LongTails.Algorithms.SeparableLogisticFourthCriticalRate
