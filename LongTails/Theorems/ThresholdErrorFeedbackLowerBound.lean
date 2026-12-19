import LongTails.TemplateLowerBound
import LongTails.Setups.ThresholdErrorFeedback
import LongTails.Proofs.PooledFeedbackLower

open LongTails.Setups.ThresholdErrorFeedback
open LongTails.Proofs.PooledFeedback

namespace OracleTemplate.ThresholdErrorFeedbackLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let K := ⌊Real.sqrt (p.L * p.R ^ 2 / p.ε) / 128⌋₊
  let m := 1 + ⌊p.D * p.R / (64 * p.ε * Real.sqrt K)⌋₊
  K * m

theorem result : NonConvergence LongTails.Setups.ThresholdErrorFeedback.spec budget := by
  intro p hp A _ b hb
  change LongTails.Setups.PooledErrorFeedback.Params at p
  change Fin 1 → ℕ at b
  obtain ⟨hv,hK,hd⟩ := hp
  let K := ⌊Real.sqrt (p.L * p.R ^ 2 / p.ε) / 128⌋₊
  let m := 1 + ⌊p.D * p.R / (64 * p.ε * Real.sqrt K)⌋₊
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
  change K = k+1 at hk
  have hm : m = 1 + ⌊p.D * p.R / (64 * p.ε * Real.sqrt (k+1 : ℕ))⌋₊ := by rw [← hk]
  have hdim : 2 ^ 20 * ((k+1)*m + 1) * (k+1) ^ 5 ≤ p.d := by rw [← hk]; exact hd
  have hn : b 0 < (k+1)*m := by rw [← hk]; exact hb (0 : Fin 1)
  rw [show b = fun _ => b 0 by funext i; rw [Subsingleton.elim i 0]]
  exact hard p hv hk.symm hm hdim hn A

end OracleTemplate.ThresholdErrorFeedbackLowerBound
