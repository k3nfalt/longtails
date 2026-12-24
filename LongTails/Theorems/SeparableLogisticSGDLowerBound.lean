import LongTails.Setups.SeparableLogisticLossSGD
import LongTails.Proofs.SeparableLogisticSGDLowerAssembly
import LongTails.TemplateLowerBound

namespace LongTails.Theorems.SeparableLogisticSGDLowerBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.SeparableLogisticLossSGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ) ^ 2
  ⌈κ * min (p.n : ℝ) (1 / (p.ε * Real.log κ)) / 400⌉₊

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossSGD.spec budget := by
  intro p hv A hA b hb
  have heq : b = fun _ => b (0 : Fin 1) :=
    funext fun i => congrArg b (Subsingleton.elim (α := Fin 1) i 0)
  rw [heq]
  exact LongTails.Proofs.SeparableLogisticSGDLowerAssembly.failure p hv A hA (b (0 : Fin 1))
    (Nat.lt_ceil.1 (hb (0 : Fin 1)))

end LongTails.Theorems.SeparableLogisticSGDLowerBound
