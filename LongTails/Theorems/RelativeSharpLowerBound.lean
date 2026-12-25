import LongTails.TemplateLowerBound
import LongTails.Setups.RelativeSharpHighDimensional
import LongTails.Proofs.RelativeSharpLower

namespace LongTails.Theorems.RelativeSharpLowerBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.RelativeSharpHighDimensional.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌊Real.log (p.D / p.ε) / (1024 * (p.μ / p.L - p.α) ^ 2)⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.RelativeSharpHighDimensional.spec budget := by
  intro p hp A _ b hb
  have he : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim _ _)
  rw [he]
  exact LongTails.Proofs.RelativeSharpLower.impossible p hp A (b 0) (Nat.lt_succ_iff.mp (hb 0))

end LongTails.Theorems.RelativeSharpLowerBound
