import LongTails.Setups.RandomStartLogistic
import LongTails.Proofs.MeanLogisticUpper

open LongTails.Setups.RandomStartLogistic LongTails.Algorithms.JointLogistic
open LongTails.Proofs.MeanLogistic

namespace OracleTemplate.RandomStartLogistic

noncomputable def budget :
    (let S := LongTails.Setups.RandomStartLogistic.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  ⌈2^17 * κ * Δ * min (p.n : ℝ) (Real.log (2 / p.ε) / p.ε)⌉₊

theorem result : Convergence LongTails.Setups.RandomStartLogistic.spec budget := by
  refine ⟨fun p => algorithm p (budget p (0 : Fin 1)), ?_, fun p _ => ⟨law p (budget p (0 : Fin 1)), rfl⟩⟩
  intro p hp I O hO
  exact (joint_run I (law p (budget p (0 : Fin 1))) O hO (budget p) (upper I hp)).2

end OracleTemplate.RandomStartLogistic
