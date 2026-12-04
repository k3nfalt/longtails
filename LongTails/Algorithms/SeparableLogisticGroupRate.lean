import LongTails.Algorithms.SeparableLogisticGrowingRate

namespace LongTails.Algorithms.SeparableLogisticGroupRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) (r : ℕ) : ℕ :=
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let k:ℝ:=r+2
  let C:=k+n^2/((n-k)^2-k)
  let m:=min (1/2) (n*p.ε/2)
  let d:=512*(max 0 (c-C)+m/(2^20*n))
  let U:=2*(c+1)*n
  let Y:=Real.log (U/m)
  let K:=⌊Y/Real.log (3/2)⌋₊+1
  let J:=⌊Y/Real.log (1/(4*d))⌋₊+1
  let I:=⌊Real.log (4*(c+1))/Real.log (3/2)⌋₊+1
  let N:=max ((K+1)^(r-1)*(K+2)) (2*(J+1)^(r+1))
  ⌈2*U⌉₊+I*N+4

noncomputable def rate (p : Params) (r : ℕ) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(2^24*n*((r:ℝ)+8)^2)
  let θ:=e*m/(8*n*(count p r:ℝ))
  max (4*n/m) (4/(θ*e*m))*n/p.R^2

noncomputable def combined (p : Params) (r : ℕ) : ℝ :=
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let k:ℝ:=r+2
  let C:=k+n^2/((n-k)^2-k)
  if c≤C+1/(128*n) then rate p r else if c≤k+1+1/256 then
    SeparableLogisticGrowingRate.rate p (r-1) else SeparableLogisticGrowingRate.rate p r

end LongTails.Algorithms.SeparableLogisticGroupRate
