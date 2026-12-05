import LongTails.Setups.SeparableLogisticLossGD
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LongTails.Algorithms.SeparableLogisticSingleHelperRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) : ℕ :=
  let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
  let δ:=(9-(p.R/p.γ)^2)/2^26
  let J:=⌊80/δ⌋₊+1
  let K:=⌊Real.log (80/m)/Real.log (19/18)⌋₊+1
  1+J*(2*(K+2))

noncomputable def rate (p : Params) : ℝ :=
  let m:=min (1/2) ((p.n:ℝ)*p.ε/2)
  let δ:=(9-(p.R/p.γ)^2)/2^26
  2^20*(count p:ℝ)/(δ^2*m^3)*(p.n:ℝ)/p.R^2

end LongTails.Algorithms.SeparableLogisticSingleHelperRate
