import LongTails.Setups.SegmentGeneralizedSmoothConvex
import LongTails.Proofs.RadiusAdaptiveRate

namespace LongTails.Theorems.RadiusAdaptiveGeneralizedAcceleration

open OracleTemplate Algorithms.RadiusAdaptiveDamping Proofs.RadiusAdaptiveRate
open Setups.SegmentGeneralizedSmoothConvex (spec)

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌈2 ^ 20 * (1 + p.L1 * p.R + Real.sqrt (p.L0 * p.R^2 / p.ε))⌉₊

theorem result : Convergence Setups.SegmentGeneralizedSmoothConvex.spec budget := by
  refine ⟨algorithm, ?_, fun _ _ => trivial⟩
  rintro p ⟨h0,h1,hR,hε⟩ f O ⟨H,ho,u,hu,hd⟩
  refine ⟨u,hu,Filter.Eventually.of_forall ?_⟩
  intro seed
  let N := budget p 0
  change f (execute O (algorithm p.toPublic) (fun _ => N) seed.1 seed.2) - f u ≤ p.ε
  rw [execute_eq_of_answer_eq O (gradient f) (fun k x v => ho k v x),
    execute_iterate (gradient f) (algorithm p.toPublic) N seed.1]
  apply accuracy H hu h0 h1 hR hε hd N
  dsimp [N, budget]
  norm_num only [show (2 : ℝ) ^ 20 = 1048576 by norm_num]
  exact Nat.le_ceil _

end LongTails.Theorems.RadiusAdaptiveGeneralizedAcceleration
