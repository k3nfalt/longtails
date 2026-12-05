import LongTails.Algorithms.SeparableLogisticGrowingRate

namespace LongTails.Algorithms.SeparableLogisticLevelRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def cost (J K : ℕ) (a b : ℝ) : ℕ → ℕ → ℝ
  | 0,_=>(K+4:ℕ)+1+a+(K+4:ℕ)*b
  | r+1,n=>(1+a)*(2*(∑ i∈Finset.range (r+2),J.choose i))+
      ∑ j∈Finset.range n,(1+cost J K a b r (j+1))

noncomputable def count (p : Params) (r : ℕ) : ℕ :=
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(4096*n*(r+9))
  let d:=max 0 (c-(r+4))+(r+9)*e
  let U:=2*(c+1)*n
  let Y:=Real.log (U/m)
  let K:=⌊Y/Real.log 2⌋₊+1
  let J:=⌊Y/Real.log (1+1/(128*d))⌋₊+1
  let I:=⌊Real.log (4*(c+1))/Real.log 2⌋₊+1
  let W:=⌊Y/Real.log (1/(16*d))⌋₊+1
  let N:=⌈cost K J (Y/Real.log (3/2)) (Y/Real.log (1/(16*d))) r W⌉₊+1
  ⌈2*U⌉₊+I*N+4

noncomputable def rate (p : Params) (r : ℕ) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(4096*n*(r+9))
  let θ:=e*m/(8*n*(count p r:ℝ))
  (max (4*n/m) (4/(θ*e*m)))*n/p.R^2

end LongTails.Algorithms.SeparableLogisticLevelRate
