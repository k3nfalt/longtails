import LongTails.Setups.SeparableLogisticLossGD
import Mathlib.Data.Nat.Choose.Sum

open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.LogisticTargetLoss

noncomputable def lowStep (p : Params) : ℝ :=
  let l := Real.log (2/p.ε)
  if Real.log 2 - p.ε ≤ 1/32 then 1/8/p.R^2
  else if (p.n : ℝ) ≤ l/p.ε then p.n/p.R^2
  else 2*l/p.R^2

noncomputable def fineStep (p : Params) : ℝ := 1/Real.sqrt p.ε/p.R^2

noncomputable def rankCount (p : Params) : ℕ :=
  let κ := (p.R/p.γ)^2
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  ⌈4*p.n*κ⌉₊+(∑ i ∈ Finset.range (⌊κ⌋₊+2), K.choose i)+1

noncomputable def rankStep (p : Params) : ℝ :=
  32*(p.R/p.γ)^2*rankCount p/p.ε^2/p.R^2

noncomputable def sampleCount (p : Params) : ℕ :=
  let κ := (p.R/p.γ)^2
  let K := ⌊Real.log (4*κ/p.ε)/Real.log (1+1/(2*κ))⌋₊+1
  (⌊4*p.n*κ⌋₊+1)*(K+1)^(p.n : ℕ)

noncomputable def sampleStep (p : Params) : ℝ :=
  256*((p.R/p.γ)^2)^3*sampleCount p/p.ε^3/p.R^2

end LongTails.Algorithms.LogisticTargetLoss
