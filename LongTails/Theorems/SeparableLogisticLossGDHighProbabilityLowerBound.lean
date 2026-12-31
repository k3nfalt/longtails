import LongTails.TemplateLowerBound
import LongTails.Setups.SeparableLogisticLossGDHighProbability
import LongTails.Proofs.RandomLogisticLower

open LongTails.Proofs.RandomLower

namespace OracleTemplate.SeparableLogisticLossGDHighProbabilityLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGDHighProbability.spec;
      S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  ⌈κ * Δ * min (p.n : ℝ) (Real.log (2 / p.ε) / p.ε) / 2^100⌉₊

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGDHighProbability.spec budget := by
  intro p hp A ha b hb
  obtain ⟨μ,rfl⟩ := ha
  exact probability_lower (p := p.toParams) hp.1 hp.2 μ b (hb (0 : Fin 1))

end OracleTemplate.SeparableLogisticLossGDHighProbabilityLowerBound
