import LongTails.Algorithms.SeparableLogisticVirtualFace
open LongTails.Setups.SeparableLogisticLossGD
namespace LongTails.Algorithms.SeparableLogisticFiniteFace
noncomputable def count (p:Params):ℕ:=
  let n:ℝ:=p.n
  let C:=2+n^2/((n-2)^2-2)
  let m:=min (1/2) (n*p.ε/2)
  let Z:=10*n/m
  let e:=20000*max 0 ((p.R/p.γ)^2-C)+1/(10^16*Z)
  (10^17+20)*(p.n:ℕ)+⌊Real.log Z/Real.log (1+1/(64*e))⌋₊+9
noncomputable def scale (p:Params):ℝ:=
  let n:ℝ:=p.n
  let m:=min (1/2) (n*p.ε/2)
  let Z:=10*n/m
  let τ:=m/(10^21*Z)
  let κ:=min τ (1/(1000*n))
  let θ:=min (κ*(m/500)/(8*n)) (τ/(4*n*((count p:ℝ)+1)))
  max (200*n/(m/500)) (max (2048/θ) (max (4/(θ*κ*(m/500))) (4/(θ*τ))))

def eligible (p:Params):Prop:=
  let n:ℝ:=p.n
  let C:=2+n^2/((n-2)^2-2)
  5≤(p.n:ℕ) ∧ (p.n:ℕ)≤24 ∧ n*p.ε≤1 ∧ (p.R/p.γ)^2-C≤1/10^15

noncomputable def price (p:Params):ℕ:=
  let n:ℝ:=p.n
  let c:=(p.R/p.γ)^2
  let C:=2+n^2/((n-2)^2-2)
  ⌈10^18*(n+Real.log (2/p.ε)/Real.log (4/max p.ε (c-C)))⌉₊

open scoped Classical in
noncomputable def intervalBound (p : Params) : ℕ :=
  if 5≤(p.n:ℕ) then min (SeparableLogisticVirtualFace.cap p) (SeparableLogisticIntervalChoice.cap p)
  else SeparableLogisticIntervalChoice.cap p

open scoped Classical in
noncomputable def intervalStep (p : Params) : ℝ :=
  if 5≤(p.n:ℕ) ∧ SeparableLogisticVirtualFace.cap p < SeparableLogisticIntervalChoice.cap p then
    SeparableLogisticVirtualFace.scale p*(p.n:ℝ)/p.R^2
  else SeparableLogisticIntervalChoice.stepSize p

open scoped Classical in
noncomputable def available (p:Params):ℕ:=
  if eligible p then min (price p) (intervalBound p) else intervalBound p

open scoped Classical in
noncomputable def stepSize (p:Params):ℝ:=
  if eligible p ∧ price p < intervalBound p then scale p*(p.n:ℝ)/p.R^2 else intervalStep p

open scoped Classical in
noncomputable def chosen (p:Params):ℝ:=
  if available p < SeparableLogisticIntervalChoice.previous p then stepSize p
  else SeparableLogisticThreeRowRate.chosen p

noncomputable def algorithm (p:Params):=gd p (chosen p)

end LongTails.Algorithms.SeparableLogisticFiniteFace
