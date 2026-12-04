import LongTails.Algorithms.SeparableLogisticFifthInnerRate
import LongTails.Algorithms.SeparableLogisticBinomialRate

namespace LongTails.Algorithms.SeparableLogisticFifthPulseRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let d:=max 0 ((p.R/p.γ)^2-5)+16*m/(4096*n)
  let Y:=Real.log (10*n/m)
  let K:=⌊Y/Real.log (3/2)⌋₊+1
  let J:=⌊Y/Real.log (1+1/(128*d))⌋₊+1
  20*(p.n:ℕ)+8*(K+32*((K+5)^2+(J+5)^3)+2)+2

noncomputable def rate (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(4096*n)
  let θ:=e*m/(8*n*(count p:ℝ))
  let B:=max (4*n/m) (4/(θ*e*m))
  B*n/p.R^2

noncomputable def combined (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let C:=4+n^2/((n-4)^2-4)
  if (p.R/p.γ)^2≤C+1/(100*n) then SeparableLogisticFifthInnerRate.rate p
  else if (p.R/p.γ)^2≤5+1/256 then rate p else SeparableLogisticBinomialRate.rate p

end LongTails.Algorithms.SeparableLogisticFifthPulseRate
