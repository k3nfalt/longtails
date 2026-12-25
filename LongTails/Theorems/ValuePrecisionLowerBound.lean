import LongTails.TemplateLowerBound
import LongTails.Setups.ValuePrecisionStationarity
import LongTails.Proofs.ValuePrecisionHardness

open OracleTemplate LongTails.Proofs.ValuePrecisionHardness

namespace LongTails.Theorems.ValuePrecisionLowerBound

noncomputable def budget : (let S := LongTails.Setups.ValuePrecisionStationarity.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌊max (p.k + p.L * p.Δ / (2 ^ 25 * p.ε ^ 2))
    (p.k * Real.sqrt (p.L * min p.η p.Δ) / (128 * p.ε))⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.ValuePrecisionStationarity.spec budget := by
  intro p hp A _ b hb
  rw [show b = fun _ => b 0 from funext fun i => congrArg b (Subsingleton.elim i 0)]
  exact hardness p hp A _ (Nat.le_of_lt_succ (hb 0))

end LongTails.Theorems.ValuePrecisionLowerBound
