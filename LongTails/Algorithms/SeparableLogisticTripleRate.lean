import LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Algorithms.SeparableLogisticTripleRate

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def rate (p : Params) : ℝ :=
  let m := min (1/2) ((p.n:ℝ)*p.ε/2)
  let θ := m/10^19
  let δ := m/10^9
  max (2/m) (1/(θ*δ))*(p.n:ℝ)/p.R^2

noncomputable def boundaryCount (ε d : ℝ) : ℕ :=
  2+10^8*(4+⌊24*Real.log (2/ε)/Real.log (1/d)⌋₊)

noncomputable def boundaryRate (p : Params) : ℝ :=
  let d := (p.R/p.γ)^2-33/4
  let m := min (1/2) ((p.n:ℝ)*p.ε/2)
  let δ := min (m/10^9) d
  let θ := δ/((boundaryCount p.ε d:ℝ)+1)
  max (2/m) (1/(θ*δ))*(p.n:ℝ)/p.R^2

end LongTails.Algorithms.SeparableLogisticTripleRate
