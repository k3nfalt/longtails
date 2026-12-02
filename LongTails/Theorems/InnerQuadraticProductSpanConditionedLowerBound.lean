import LongTails.TemplateLowerBound
import LongTails.Setups.InnerQuadraticProductSpanConditionedHardness
import LongTails.Proofs.InnerQuadraticProductSpanConditioned

namespace LongTails.Theorems.InnerQuadraticProductSpanConditionedLowerBound

open OracleTemplate LongTails.Setups.InnerQuadraticProductSpanConditioned
open LongTails.Proofs.InnerQuadraticProductSpanConditioned

noncomputable def budget :
    (let S := LongTails.Setups.InnerQuadraticProductSpanConditionedHardness.spec
     S.Params → Fin S.numOracles → ℕ) := fun p _ ↦
  let κ := spectralRatio p.problem.q
  let ε := p.problem.accuracy
  min (p.problem.dimension - (1 + 2 * p.T)) (⌈Real.sqrt κ / 4 * Real.log (1 / (4 * ε))⌉₊ - 2)

theorem result :
    NonConvergence LongTails.Setups.InnerQuadraticProductSpanConditionedHardness.spec budget := by
  intro p ⟨hp, hthird, hT, hd, hpos⟩ A ha b hb
  have hN := hb 0
  change b 0 ≤ min (p.problem.dimension - (1 + 2 * p.T))
    (⌈Real.sqrt (spectralRatio p.problem.q) / 4 *
      Real.log (1 / (4 * p.problem.accuracy))⌉₊ - 2) at hN
  have hd' : b 0 ≤ p.problem.dimension - (1 + 2 * p.T) := hN.trans (min_le_left _ _)
  have hr := hN.trans (min_le_right _ _)
  have hceil :
      (b 0 + 1 : ℕ) <
        ⌈Real.sqrt (spectralRatio p.problem.q) / 4 *
          Real.log (1 / (4 * p.problem.accuracy))⌉₊ := by
    have ht : 1 < ⌈Real.sqrt (spectralRatio p.problem.q) / 4 *
        Real.log (1 / (4 * p.problem.accuracy))⌉₊ :=
      Nat.lt_ceil.mpr (by simpa using hpos)
    omega
  have hlog : (b 0 + 1 : ℝ) <
      Real.sqrt (spectralRatio p.problem.q) / 4 * Real.log (1 / (4 * p.problem.accuracy)) := by
    exact_mod_cast (Nat.lt_ceil.mp hceil)
  have hgap := power_accuracy_of_log_budget hp.2.2.2 hthird hp.2.1 (b 0) hlog
  have heq : b = fun _ ↦ b 0 := funext fun i ↦ congrArg b (Subsingleton.elim i 0)
  rw [heq]
  exact ⟨hardInstanceQ p.problem.dimension p.problem.q, hardOracleQ p.problem.dimension p.problem.q,
    hard_admissibleQ p.problem hp,
    small_budget_failureQ p.problem hp (b 0) p.T (by omega) hT hgap A ha⟩

end LongTails.Theorems.InnerQuadraticProductSpanConditionedLowerBound
