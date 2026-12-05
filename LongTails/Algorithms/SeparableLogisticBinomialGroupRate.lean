import LongTails.Algorithms.SeparableLogisticGrowingRate

namespace LongTails.Algorithms.SeparableLogisticBinomialGroupRate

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
  let N:=2*max ((K+r).choose r) ((J+r+1).choose (r+1))
  ⌈2*U⌉₊+I*N+4

noncomputable def rate (p : Params) (r : ℕ) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(2^24*n*((r:ℝ)+8)^2)
  let θ:=e*m/(8*n*(count p r:ℝ))
  max (4*n/m) (4/(θ*e*m))*n/p.R^2

end LongTails.Algorithms.SeparableLogisticBinomialGroupRate
