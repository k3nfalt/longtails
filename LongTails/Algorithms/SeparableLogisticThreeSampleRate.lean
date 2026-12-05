import LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.SeparableLogisticThreeSampleRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def threshold (g m : ℝ) := g^3*m/2^18
noncomputable def temperature (g m : ℝ) := 1/(g*threshold g m*threshold g m)
noncomputable def logarithm (g m : ℝ) := 1+Real.log (1+2*(6/g^2)/(g*m))

noncomputable def rate (p : Params) :=
  temperature (p.γ/(2*p.R)) (p.ε/4)*(p.n:ℝ)/p.R^2

def regime (p : Params) : Prop :=
  let c := (p.R/p.γ)^2
  let L := Real.log (1/p.ε)
  (p.n:ℕ)=3 ∧ 33/4+1/10^6≤c ∧ 16384≤L ∧ 2*Real.log c+Real.log L+320≤L

end LongTails.Algorithms.SeparableLogisticThreeSampleRate
