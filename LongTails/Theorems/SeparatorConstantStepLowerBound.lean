import LongTails.Setups.SeparatorConstantStep
import LongTails.Proofs.SeparatorConstantStepInstance

open OracleTemplate

namespace LongTails.Theorems.SeparatorConstantStepLowerBound

open LongTails.Setups.SeparatorConstantStep LongTails.Proofs.SeparatorConstantStepInstance

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := p.R ^ 2 / p.γ ^ 2
  ⌊p.n * c / 16384⌋₊

theorem result : NonConvergence spec budget := nonConvergence

end LongTails.Theorems.SeparatorConstantStepLowerBound
