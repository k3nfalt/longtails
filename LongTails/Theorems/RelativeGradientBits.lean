import LongTails.Setups.RelativeGradientBits
import LongTails.Proofs.RelativeBitsDescent

open OracleTemplate

namespace LongTails.Theorems.RelativeGradientBits

noncomputable def budget : (let S := LongTails.Setups.RelativeGradientBits.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  min ⌈3 * p.L * p.Δ / (p.ρ * p.ε ^ 2)⌉₊ (⌈5 * (p.d : ℝ) / p.B⌉₊ * ⌈6 * p.L * p.Δ / p.ε ^ 2⌉₊)

theorem result : Convergence LongTails.Setups.RelativeGradientBits.spec budget := by
  refine ⟨LongTails.Algorithms.RelativeGradientBits.solver, ?_, fun _ _ => trivial⟩
  intro p hp f O hO
  exact LongTails.Proofs.RelativeBitsDescent.guarantee p f hp O hO

end LongTails.Theorems.RelativeGradientBits
