import LongTails.Setups.SeparableLogisticLossGD
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LongTails.Algorithms.SeparableLogisticFourContactRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) : ℕ :=
  let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
  let e:=m/2^48
  let q:=max 0 ((p.R/p.γ)^2-9)
  let d:=16*(q+64*e)
  let K:=⌊Real.log (80/m)/Real.log (21/20)⌋₊+1
  let I:=⌊Real.log (80/m)/Real.log (1/(16*d))⌋₊+1
  1+(80*2^32+1)*max (2*(K+2)) (2*(I+1)^2)

noncomputable def rate (p : Params) : ℝ :=
  let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
  let e:=m/2^48
  2^20*(count p:ℝ)/(e^2*m^3)*(p.n:ℝ)/p.R^2

end LongTails.Algorithms.SeparableLogisticFourContactRate
