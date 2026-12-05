import LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.SeparableLogisticFourthRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let K:=⌊Real.log (10*n/m)/Real.log (3/2)⌋₊
  20*(p.n:ℕ)+8*K+34

noncomputable def rate (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=1/(16000*n)
  let θ:=e*m/(8*n*(count p:ℝ))
  let B:=max (2*n/m) (4/(θ*e*m))
  B*n/p.R^2

end LongTails.Algorithms.SeparableLogisticFourthRate
