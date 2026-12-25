import LongTails.Setups.HighDimensionalRelativeGradientBits
import LongTails.Proofs.RelativeBitsFailure
import LongTails.TemplateLowerBound

open OracleTemplate

namespace LongTails.Theorems.RelativeGradientBitsLowerBound

noncomputable def budget : (let S := LongTails.Setups.HighDimensionalRelativeGradientBits.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let r := min (1 / p.ρ) (1 + (p.d : ℝ) / p.B)
  ⌊r * p.L * p.Δ / (2 ^ 128 * p.ε ^ 2)⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.HighDimensionalRelativeGradientBits.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.lt_succ_iff] at hb
  have heq : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [heq]
  exact LongTails.Proofs.RelativeBitsFailure.failure p hp A (b 0) (hb 0)

end LongTails.Theorems.RelativeGradientBitsLowerBound
