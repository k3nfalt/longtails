import LongTails.TemplateLowerBound
import LongTails.Setups.HighDimensionalCorruptedSharpConvex
import LongTails.Proofs.CorruptedSharpLower

open OracleTemplate LongTails.Setups.HighDimensionalCorruptedSharpConvex

namespace LongTails.Theorems.CorruptedSharpConvexLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → NatWithMinusOne) := fun p _ =>
  let κ := p.L / p.μ
  ⌊(κ^2 * (1 + Real.log (p.μ*p.D/p.ε)) + κ*p.k) / 2^13⌋₊

theorem result : NonConvergence LongTails.Setups.HighDimensionalCorruptedSharpConvex.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.cast_le] at hb
  have he : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [he]
  exact LongTails.Proofs.CorruptedSharpLower.failure p A hp (b 0) (hb 0)

end LongTails.Theorems.CorruptedSharpConvexLowerBound
