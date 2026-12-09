import LongTails.Setups.SeparableLogisticLossGD
import Mathlib.Data.Nat.Choose.Sum

namespace LongTails.Algorithms.SeparableLogisticBinomialRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def count (p : Params) : ℕ :=
  let n := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let d := ⌊c-1/(512*n*c)⌋₊-2
  let J := ⌊Real.log (16*c)/Real.log 2⌋₊+1
  let K := ⌊Real.log (16*c*max n (1/p.ε))/Real.log 2⌋₊+1
  ⌈16*n*c⌉₊+2*J*(∑ i ∈ Finset.range (d+1),K.choose i)+2

noncomputable def rate (p : Params) : ℝ :=
  let n := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let e := 1/(4096*n*c*(c+8))
  let m := min (1/2) (n*p.ε/2)
  let θ := e*m/(n*(count p))
  let B := max (2/m) (1/(θ*e*m))
  B*n/p.R^2

end LongTails.Algorithms.SeparableLogisticBinomialRate
