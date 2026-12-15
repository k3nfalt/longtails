import LongTails.Setups.AdaptiveNormMixture
import LongTails.Proofs.ExploratoryExecution

namespace LongTails.Theorems.ExploratoryAcceleration

open OracleTemplate LongTails.Algorithms.ExploratoryAcceleration
open LongTails.Proofs.ExploratoryAcceleration

noncomputable def budget :
    (let S := LongTails.Setups.AdaptiveNormMixture.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ =>
    let S := ∑ i, Real.sqrt ((1 + Real.log p.k + p.c i) * p.L i) * p.r i
    let D := S + Real.sqrt (p.ρ * p.R ^ 2 + (1 + p.J) * p.B) + p.J * Real.sqrt p.ε
    1 + 2 * ⌈1024 * D / Real.sqrt p.ε +
      2 * ∑ i, Real.log (1 + 12 * D * Real.sqrt (p.L i) / p.a i)⌉₊

theorem result : Convergence LongTails.Setups.AdaptiveNormMixture.spec budget := by
  refine ⟨algorithm, ?_, fun _ _ => trivial⟩
  rintro p hp f O ⟨g, U, h, ho⟩
  refine ⟨U, h.minimum, Filter.Eventually.of_forall ?_⟩
  intro seed
  let n := ⌈1024 * price p / Real.sqrt p.ε + 2 * corrections p⌉₊
  unfold budget
  rw [listed_eq hp]
  change f (execute O (algorithm p.toPublic) (fun _ => 1 + 2 * n) seed.1 seed.2) - f U ≤ p.ε
  rw [execute_steps p.toPublic g O ho]
  split
  · rename_i hg
    have ht := h.tangent 0 U
    rw [hg, zero_dotProduct] at ht
    linarith [hp.2.1]
  · rename_i hg
    exact accuracy hp h hg n (Nat.le_ceil _)

end LongTails.Theorems.ExploratoryAcceleration
