import LongTails.Setups.EnvelopeSaddle
import LongTails.Proofs.EnvelopeExecution

namespace LongTails.Theorems.AdaptiveEnvelopeSaddle

open OracleTemplate LongTails.Setups.EnvelopeSaddle LongTails.Proofs.EnvelopeExecution

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  3 * (2 ^ 15 * p.B + 3 * Nat.size p.K)

theorem result : Convergence LongTails.Setups.EnvelopeSaddle.spec budget := by
  refine ⟨LongTails.Algorithms.AdaptiveSaddle.algorithm, ?_, fun _ _ => trivial⟩
  rintro p ⟨hp, hB, _⟩ f O ⟨Δ, c, hb, hc, ht, hf⟩
  have h : 0 < p.B := lt_of_lt_of_le (by positivity) hB
  exact certified_output hp hb h hc ht f O hf _ (count_large hp hb h f)

end LongTails.Theorems.AdaptiveEnvelopeSaddle
