import LongTails.Algorithms.SeparableLogisticLevelRate

namespace LongTails.Algorithms.SeparableLogisticChargedLevelRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def cost (V : ℕ → ℝ) (K : ℕ) (a b : ℝ) : ℕ → ℕ → ℝ
  | 0,_=>(K+4:ℕ)+1+a+(K+4:ℕ)*b
  | r+1,n=>(1+a)*V (r+1)+∑ j∈Finset.range n,(1+cost V K a b r (j+1))

open Classical in
noncomputable def depth (K r : ℕ) : ℕ :=
  max 2 (Nat.findGreatest (fun j : ℕ=>((j:ℝ)/2)^(2^(j+1))≤2*K/(j*(r+1))) K)

noncomputable def base (K r : ℕ) : ℝ :=
  let j:ℝ:=depth K r
  max (max 2 ((j/2)^(2^(depth K r+1)))) (2*K/(j*(r+1)))

noncomputable def growth (K r : ℕ) : ℝ := 1+2/((depth K r:ℝ)*(base K r-1))

noncomputable def flat (K r : ℕ) (s : ℕ) : ℝ :=
  3*growth K r^K*(base K r^s*((depth K r:ℝ)/2)^(2^(depth K r+1)))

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
  let N:=⌈cost (flat K r) J (Y/Real.log (3/2)) (Y/Real.log (1/(16*d))) r W⌉₊+1
  ⌈2*U⌉₊+I*N+4

noncomputable def rate (p : Params) (r : ℕ) : ℝ :=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let e:=m/(4096*n*(r+9))
  let θ:=e*m/(8*n*(count p r:ℝ))
  (max (4*n/m) (4/(θ*e*m)))*n/p.R^2

end LongTails.Algorithms.SeparableLogisticChargedLevelRate
