import LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.SeparableLogisticDistributionRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def effective (g : ℝ) := max g (g^(2/3:ℝ)/1024)

noncomputable def scale (g n H : ℝ) :=
  (max 1 (g*H/(128*n*Real.log (16*H))))^(Real.log (1+g/32)/Real.log 4)

noncomputable def gridScale (g n H : ℝ) :=
  let X := max 1 (H/(128*n*Real.log (16*H)))
  X^(min 1 (g*Real.sqrt (Real.log X))/2^30)

noncomputable def gain (g n H : ℝ) := max (scale (effective g) n H) (gridScale g n H)

noncomputable def combined (g n H : ℝ) := max (gain g n H) (gridScale g 1 H)

def squareRange (p : Params) : Prop :=
  let H := 1/Real.sqrt p.ε
  let L := 1+Real.log H
  128*L≤(p.n:ℝ) ∧ (p.n:ℝ)≤H ∧ 2^76*L^3≤(p.R/p.γ)^2

def sampleRange (p : Params) : Prop :=
  let H := max (p.n:ℝ) (1/Real.sqrt p.ε)
  H≤(p.n:ℝ)*gridScale (p.γ/(2*p.R)) 1 H

noncomputable def count (p : Params) : ℕ :=
  let H := max (p.n:ℝ) (1/Real.sqrt p.ε)
  ⌈20000*(p.R/p.γ)^2*((p.n:ℝ)+H/combined (p.γ/(2*p.R)) p.n H)⌉₊

noncomputable def rate (p : Params) : ℝ :=
  let H := max (p.n:ℝ) (1/Real.sqrt p.ε)
  H*combined (p.γ/(2*p.R)) p.n H/p.R^2

end LongTails.Algorithms.SeparableLogisticDistributionRate
