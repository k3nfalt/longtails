import LongTails.Setups.RandomStartLogistic
import LongTails.Proofs.RandomLogisticLower

open LongTails.Proofs.MeanLogistic

namespace OracleTemplate.RandomStartLogisticLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.RandomStartLogistic.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  ⌈κ * Δ * min (p.n : ℝ) (Real.log (2 / p.ε) / p.ε) / 2^100⌉₊

theorem result : NonConvergence LongTails.Setups.RandomStartLogistic.spec budget := by
  intro p hp A ha b hb
  obtain ⟨μ,rfl⟩ := ha
  exact probability_lower hp μ b (hb (0 : Fin 1))

end OracleTemplate.RandomStartLogisticLowerBound
