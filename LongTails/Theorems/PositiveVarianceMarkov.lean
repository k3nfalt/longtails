import LongTails.Setups.PositiveVarianceMarkov
import LongTails.Proofs.PositiveVarianceMarkovUpper

namespace LongTails.Theorems.PositiveVarianceMarkov

open OracleTemplate LongTails.Proofs

noncomputable def budget : (let S := LongTails.Setups.PositiveVarianceMarkov.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let T := p.L * p.Δ / p.ε ^ 2
  let V := p.σ ^ 2 / p.ε ^ 2
  ⌈8 * T⌉₊ * (⌈p.τ * Real.log 16⌉₊ + ⌈1024 * p.τ * V⌉₊)

theorem result : Convergence LongTails.Setups.PositiveVarianceMarkov.spec budget :=
  ⟨MarkovNonconvexBurnInBatches.algorithm, LongTails.Proofs.PositiveVarianceMarkov.accuracy, fun _ _ => trivial⟩

end LongTails.Theorems.PositiveVarianceMarkov
