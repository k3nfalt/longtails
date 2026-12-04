import LongTails.Algorithms.SeparableLogisticFourthPolynomialRate
import LongTails.Algorithms.SeparableLogisticBinomialRate

namespace LongTails.Algorithms.SeparableLogisticFourthPulseRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) : ℕ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let d:=max 0 ((p.R/p.γ)^2-4)+m/(1024*n)
  let Y:=Real.log (10*n/m)
  let K:=⌊Y/Real.log (3/2)⌋₊+1
  let J:=⌊Y/Real.log (1+1/(128*d))⌋₊+1
  20*(p.n:ℕ)+8*(2*K+(J+5)^2+4)+2

noncomputable def rate (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(1024*n)
  let θ:=e*m/(8*n*(count p:ℝ))
  let B:=max (2*n/m) (4/(θ*e*m))
  B*n/p.R^2

noncomputable def combined (p : Params) : ℝ :=
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let C:=3+n^2/((n-3)^2-3)
  if c≤C+1/(100*n) then SeparableLogisticFourthPolynomialRate.rate p
  else if c≤4+1/256 then rate p else SeparableLogisticBinomialRate.rate p

end LongTails.Algorithms.SeparableLogisticFourthPulseRate
