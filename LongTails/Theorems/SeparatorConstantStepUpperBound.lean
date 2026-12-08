import LongTails.Setups.SeparatorConstantStep
import LongTails.Proofs.SeparatorConstantStepUpper

open OracleTemplate

namespace LongTails.Theorems.SeparatorConstantStepUpperBound

open LongTails.Setups.SeparatorConstantStep LongTails.Proofs.SeparatorConstantStepUpper

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := p.R ^ 2 / p.γ ^ 2
  ⌊3 * p.n * c⌋₊

theorem result : Convergence spec budget :=
  ⟨fun p =>
    let η := 8 * Real.log (2 * Real.exp 1 * p.n) / p.R ^ 2
    gd p η,
    fun p hp z O hO => separates_tuned p hp z O hO,
    fun p hp => ⟨_, stepsize_pos p hp, rfl⟩⟩

end LongTails.Theorems.SeparatorConstantStepUpperBound
