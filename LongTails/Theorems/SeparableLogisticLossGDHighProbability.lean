import LongTails.Setups.SeparableLogisticLossGDHighProbability
import LongTails.Proofs.RandomLogisticShadow

open LongTails.Setups.SeparableLogisticLossGDHighProbability LongTails.Algorithms.RandomLogisticBall
open LongTails.Proofs.MeanLogistic LongTails.Proofs.RandomLogistic

namespace OracleTemplate.SeparableLogisticLossGDHighProbability

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGDHighProbability.spec;
      S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  ⌈2^17 * κ * Δ * min (p.n : ℝ) (Real.log (2 / p.ε) / p.ε)⌉₊

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGDHighProbability.spec budget := by
  refine ⟨fun p => algorithm p.toParams p.δ, ?_, fun p _ => ⟨law p.toParams p.δ, rfl⟩⟩
  intro p hp I O hO
  exact (failure_run p.δ I (law p.toParams p.δ) O hO (budget p)).mpr
    (probability_upper I hp.1 hp.2.1)

end OracleTemplate.SeparableLogisticLossGDHighProbability
