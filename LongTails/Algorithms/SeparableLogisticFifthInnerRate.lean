import LongTails.Algorithms.SeparableLogisticFourthRate

namespace LongTails.Algorithms.SeparableLogisticFifthInnerRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let C:=4+n^2/((n-4)^2-4)
  let τ:=m/(2^26*n)
  let d:=2^18*(max 0 ((p.R/p.γ)^2-C)+τ)
  let K:=⌊Real.log (10*n/m)/Real.log (3/2)⌋₊+1
  let J:=⌊Real.log (10*n/m)/Real.log (1/(20*d))⌋₊+2
  20*(p.n:ℕ)+8*(K+((K+1)*(K+2)+2*J^3)+1)+2

noncomputable def rate (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(2^26*n)/(16000*n)
  let θ:=e*m/(8*n*(count p:ℝ))
  let B:=max (4*n/m) (4/(θ*e*m))
  B*n/p.R^2

end LongTails.Algorithms.SeparableLogisticFifthInnerRate
