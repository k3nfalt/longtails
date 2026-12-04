import LongTails.Algorithms.SeparableLogisticThreeSampleRate

namespace LongTails.Algorithms.SeparableLogisticThermalRate

open LongTails.Setups.SeparableLogisticLossGD

def regime (p : Params) : Prop :=
  (p.n:ℕ)=3 ∧ 33/4+1/10^6≤(p.R/p.γ)^2 ∧ 3≤1/Real.sqrt p.ε

noncomputable def rate (p : Params) :=
  let H := 1/Real.sqrt p.ε
  let c := (p.R/p.γ)^2
  if 2144*H≤2^62*c*(1+Real.log (max 1 (H/c))) then H/p.R^2
  else if 32^64≤4*c ∧ H≤(4*c)^2 then (H^2/(4*c))*(p.n:ℝ)/p.R^2
  else SeparableLogisticThreeSampleRate.rate p

end LongTails.Algorithms.SeparableLogisticThermalRate
