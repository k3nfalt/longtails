import LongTails.Setups.IntermittentPairedGradients
import LongTails.Algorithms.LocalAcceleration
import LongTails.Proofs.LocalAccelerationExecution

open LongTails.Setups.IntermittentPairedGradients
open LongTails.Algorithms.LocalAcceleration
open LongTails.Proofs.LocalAcceleration

namespace OracleTemplate.LocalAcceleration

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  2 * ⌈32 * Real.sqrt (((p.L / p.K + p.V) * p.D^2 + Real.sqrt p.K * p.σ * p.D) / (p.K * p.ε)) +
    2048 * (p.V + p.σ^2 / p.ε) * p.D^2 / (p.m * (p.K : ℝ) * p.ε)⌉₊

theorem result : Convergence LongTails.Setups.IntermittentPairedGradients.spec budget := by
  refine ⟨fun p => algorithm (tuning p) p, ?_, fun _ _ => trivial⟩
  intro p hp f O h
  obtain ⟨g, μ, ν, P, r, hd, ho, hmodel, rfl⟩ := h
  exact success g P hmodel hp hd ho

end OracleTemplate.LocalAcceleration
