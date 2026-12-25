import LongTails.TemplateLowerBound
import LongTails.Setups.HighDimensionalCoarseValueStationarity
import LongTails.Proofs.CoarseValueChain
import LongTails.Proofs.CoarseValuePulse

open OracleTemplate

namespace LongTails.Theorems.CoarseValueStationarityLowerBound

noncomputable def budget : (let S := LongTails.Setups.HighDimensionalCoarseValueStationarity.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  max (p.k + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊)
    ⌊p.k * Real.sqrt (p.L * min p.η p.Δ) / (128 * p.ε)⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.HighDimensionalCoarseValueStationarity.spec budget := by
  intro p hp A _ b hb
  have heq : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [heq]
  have hn := Nat.le_of_lt_succ (hb 0)
  rcases le_max_iff.mp hn with h | h
  · exact LongTails.Proofs.CoarseValueChain.adversary p hp A (b 0) h
  · by_cases hk : b 0 ≤ p.k
    · exact LongTails.Proofs.CoarseValueChain.adversary p hp A (b 0) (hk.trans (Nat.le_add_right _ _))
    have hk' := lt_of_not_ge hk
    exact LongTails.Proofs.CoarseValuePulse.adversary p hp A (b 0) hk'
      ((Nat.le_floor_iff' (by omega : b 0 ≠ 0)).mp h)

end LongTails.Theorems.CoarseValueStationarityLowerBound
