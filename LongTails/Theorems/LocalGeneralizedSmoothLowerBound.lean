import LongTails.TemplateLowerBound
import LongTails.Setups.LocalGeneralizedSmoothConvex
import LongTails.Proofs.LocalSmoothAccuracyChain
import LongTails.Proofs.LocalGeneralizedTransientChain
import LongTails.Proofs.TailEntropyBudget

namespace LongTails.Theorems.LocalGeneralizedSmoothLowerBound

open OracleTemplate Setups.LocalGeneralizedSmoothConvex
open Proofs

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → NatWithMinusOne) := fun p _ =>
  ⌊(Real.sqrt (p.L0 * p.R^2 / p.ε) + p.L1 * p.R) / 2 ^ 26⌋₊

theorem result : NonConvergence Setups.LocalGeneralizedSmoothConvex.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.cast_le] at hb
  have hN := hb 0
  simp only [show (2 : ℝ) ^ 26 = 67108864 by norm_num] at hN
  rw [show b = fun _ => b 0 from funext (fun i => congrArg b (Subsingleton.elim i 0))]
  obtain hzero | hs | hq := TailEntropyBudget.budget_cases _ _ (Real.sqrt_nonneg _)
    (mul_nonneg hp.2.1 hp.2.2.1.le) (b 0) hN
  · rw [hzero]
    exact LocalOracleHardFamily.zero p (LocalOraclePrefix.valid_old p hp) A
  · exact LocalSmoothAccuracyChain.failure p hp (b 0) hs.1 hs.2 A
  · exact LocalGeneralizedTransientChain.failure p hp hq.1 (b 0) hq.2 A

end LongTails.Theorems.LocalGeneralizedSmoothLowerBound
