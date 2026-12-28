import LongTails.Setups.MeanLogistic
import LongTails.Proofs.MeanLogisticUpper

open LongTails.Setups.MeanLogistic LongTails.Algorithms.JointLogistic
open LongTails.Proofs.MeanLogistic

namespace OracleTemplate.MeanLogistic

noncomputable def budget :
    (let S := LongTails.Setups.MeanLogistic.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  ⌈2^17 * κ * Δ * min (p.n : ℝ) (Real.log (2 / p.ε) / p.ε)⌉₊

theorem result : Convergence LongTails.Setups.MeanLogistic.spec budget := by
  refine ⟨fun p => algorithm p (budget p (0 : Fin 1)), ?_, fun p _ => ⟨law p (budget p (0 : Fin 1)), rfl⟩⟩
  intro p hp I O hO
  exact (joint_run I (law p (budget p (0 : Fin 1))) O hO (budget p) (upper I hp)).1

end OracleTemplate.MeanLogistic
