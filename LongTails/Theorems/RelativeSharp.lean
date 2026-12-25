import LongTails.Setups.RelativeSharp
import LongTails.Proofs.RelativeSharpDescent

namespace LongTails.Theorems.RelativeSharp

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.RelativeSharp.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌈8 * Real.log (p.D / p.ε) / (p.μ / p.L - p.α) ^ 2⌉₊

theorem result : Convergence LongTails.Setups.RelativeSharp.spec budget := by
  refine ⟨LongTails.Algorithms.RelativeSharp.method, ?_, fun _ _ => trivial⟩
  intro p hp
  exact LongTails.Proofs.RelativeSharpDescent.accuracy p hp _ (Nat.le_ceil _)

end LongTails.Theorems.RelativeSharp
