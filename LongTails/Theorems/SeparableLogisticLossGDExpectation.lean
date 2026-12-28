import LongTails.Setups.SeparableLogisticLossGDExpectation
import LongTails.Proofs.MeanLogisticUpper

open LongTails.Setups.SeparableLogisticLossGDExpectation LongTails.Algorithms.JointLogistic
open LongTails.Proofs.MeanLogistic

namespace OracleTemplate.SeparableLogisticLossGDExpectation

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGDExpectation.spec;
      S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  ⌈2^17 * κ * Δ * min (p.n : ℝ) (Real.log (2 / p.ε) / p.ε)⌉₊

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGDExpectation.spec budget := by
  let c : ℝ := 1/2048
  have hc : 0 < c ∧ c < 1/1024 := by norm_num [c]
  refine ⟨fun p => algorithm p c (budget p (0 : Fin 1)), ?_,
    fun p _ => ⟨law p c (budget p (0 : Fin 1)), rfl⟩⟩
  intro p hp I O hO
  exact (joint_run I (law p c (budget p (0 : Fin 1))) O hO (budget p) (upper I hp hc)).1

end OracleTemplate.SeparableLogisticLossGDExpectation
