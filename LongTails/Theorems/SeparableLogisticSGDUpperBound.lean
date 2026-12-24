import LongTails.Setups.SeparableLogisticLossSGD
import LongTails.Algorithms.SeparableLogisticSGD
import LongTails.Proofs.SeparableLogisticSGDUpperAssembly

namespace LongTails.Theorems.SeparableLogisticSGDUpperBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.SeparableLogisticLossSGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ) ^ 2
  let ρ := Real.log (8 / p.ε)
  let B := 32 * κ * ρ ^ 2 / p.ε
  ⌈B * (1 + Real.log B)⌉₊

theorem result : Convergence LongTails.Setups.SeparableLogisticLossSGD.spec budget := by
  refine ⟨fun p => LongTails.Algorithms.SeparableLogisticSGD.lastIterate p,
    fun p hv I oracle hadm => ?_, fun p hv => ⟨LongTails.Algorithms.SeparableLogisticSGD.stepSize p,
      LongTails.Proofs.SeparableLogisticSGDUpperAssembly.stepSize_pos p hv, rfl⟩⟩
  exact LongTails.Proofs.SeparableLogisticSGDUpperAssembly.success p hv I oracle hadm

end LongTails.Theorems.SeparableLogisticSGDUpperBound
