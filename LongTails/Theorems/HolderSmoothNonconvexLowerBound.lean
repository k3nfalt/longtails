import LongTails.TemplateLowerBound
import LongTails.Setups.HighDimensionalHolderSmoothNonconvex
import LongTails.Proofs.HolderLowerBound

open OracleTemplate LongTails.Setups.HolderSmoothNonconvex

namespace LongTails.Theorems.HolderSmoothNonconvexLowerBound

noncomputable def budget : (let S := LongTails.Setups.HighDimensionalHolderSmoothNonconvex.spec; S.Params → Fin S.numOracles → NatWithMinusOne) := fun p _ =>
  let X := p.Δ * p.H ^ (1 / p.ν) / p.ε ^ ((1 + p.ν) / p.ν)
  ⌊X / (2 ^ (72 / p.ν) * (1 + Real.log (1 + X)) ^ (2 * (1 + p.ν) / p.ν))⌋₊

theorem result : NonConvergence LongTails.Setups.HighDimensionalHolderSmoothNonconvex.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.cast_le] at hb
  have heq : b = fun _ => b 0 := by funext i; rw [Subsingleton.elim i 0]
  let N := b 0
  have heq' : b = fun _ => N := heq
  rw [heq']
  exact LongTails.Proofs.HolderLowerBound.exists_failure p hp A N (hb 0)

end LongTails.Theorems.HolderSmoothNonconvexLowerBound
