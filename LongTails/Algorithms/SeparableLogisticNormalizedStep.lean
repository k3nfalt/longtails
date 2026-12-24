import LongTails.Setups.SeparableLogisticStepPolicy

namespace LongTails.Algorithms.SeparableLogisticNormalizedStep

open LongTails.Setups.SeparableLogisticStepPolicy

noncomputable def stepLength (p : Params) : ℝ :=
  let κ := (p.R / p.γ) ^ 2
  let L := Real.log (2 * p.n / p.ε)
  2 * κ * L / p.γ

noncomputable def policy (p : Params) : Policy p := fun h =>
  match h.getLast? with
  | some r => stepLength p / ‖r.1‖
  | none => 0

noncomputable def normalizedGd (p : Params) := gd p (policy p)

end LongTails.Algorithms.SeparableLogisticNormalizedStep
