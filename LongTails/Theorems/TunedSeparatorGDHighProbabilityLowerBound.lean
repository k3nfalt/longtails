import LongTails.TemplateLowerBound
import LongTails.Setups.TunedSeparatorGDHighProbability
import LongTails.Proofs.TunedSeparatorRandom

namespace OracleTemplate.TunedSeparatorGDHighProbabilityLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.TunedSeparatorGDHighProbability.spec;
      S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌈p.n * (p.R / p.γ) ^ 2 / 2 ^ 60⌉₊

theorem result : NonConvergence LongTails.Setups.TunedSeparatorGDHighProbability.spec budget := by
  intro p hp A ha b hb
  obtain ⟨μ,rfl⟩ := ha
  exact LongTails.Proofs.TunedSeparatorRandom.lower hp μ b (hb (0 : Fin 1))

end OracleTemplate.TunedSeparatorGDHighProbabilityLowerBound
