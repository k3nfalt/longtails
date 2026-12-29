import LongTails.Setups.TunedSeparatorGD
import LongTails.Algorithms.TunedSeparatorGD
import LongTails.Proofs.TunedSeparatorGDUpper

open LongTails.Setups.TunedSeparatorGD
open LongTails.Algorithms.TunedSeparatorGD
open LongTails.Proofs.TunedSeparatorGDUpper

namespace OracleTemplate.TunedSeparatorGD

noncomputable def budget : (let S := LongTails.Setups.TunedSeparatorGD.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊3 * p.n * (p.R / p.γ) ^ 2⌋₊

theorem result : Convergence LongTails.Setups.TunedSeparatorGD.spec budget := by
  refine ⟨method, ?_, ?_⟩
  · intro p hp z O hO
    obtain ⟨_, _, hγ, hR⟩ := hp
    exact Filter.Eventually.of_forall fun ω => tuned_output p hγ (by linarith) z O hO ω.1 ω.2
  · intro p hp
    obtain ⟨_, _, hγ, hR⟩ := hp
    have h : 0 < p.R := by linarith
    exact ⟨_, 0, div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le (logTerm_ge_one p))) (sq_pos_of_pos h),
      Or.inr rfl, rfl⟩

end OracleTemplate.TunedSeparatorGD
