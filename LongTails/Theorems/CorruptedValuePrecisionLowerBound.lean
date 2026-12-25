import LongTails.TemplateLowerBound
import LongTails.Setups.HighDimensionalCorruptedValuePrecision
import LongTails.Proofs.PrecisionDelay
import LongTails.Proofs.PrecisionPulse

open OracleTemplate

namespace LongTails.Theorems.CorruptedValuePrecisionLowerBound

noncomputable def budget : (let S := LongTails.Setups.HighDimensionalCorruptedValuePrecision.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  max (p.k + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊)
    ⌊p.k * Real.sqrt (p.L * min p.η p.Δ) / (128 * p.ε)⌋₊ + 1

theorem result :
    NonConvergence LongTails.Setups.HighDimensionalCorruptedValuePrecision.spec budget := by
  intro p hp A _ b hb
  have hn := Nat.le_of_lt_succ (hb 0)
  rw [show b = fun _ => b 0 from funext fun i => congrArg b (Subsingleton.elim i 0)]
  by_cases h : b 0 ≤ p.k + ⌊p.L * p.Δ / (2 ^ 25 * p.ε ^ 2)⌋₊
  · exact Proofs.PrecisionDelay.adversary p hp A _ h
  · exact Proofs.PrecisionPulse.adversary p hp A _ (by omega) ((le_max_iff.mp hn).resolve_left h)

end LongTails.Theorems.CorruptedValuePrecisionLowerBound
