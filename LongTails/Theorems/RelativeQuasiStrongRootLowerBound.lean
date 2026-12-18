import LongTails.TemplateLowerBound
import LongTails.Setups.RelativeQuasiStrongRoot
import LongTails.Proofs.RelativeRootLowerBound

namespace LongTails.Theorems.RelativeQuasiStrongRootLowerBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.RelativeQuasiStrongRoot.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let M := 4096 / p.α
  ⌊min (Real.sqrt (p.d / (8192 * M ^ 2))) (((p.d : ℝ) / 524288) ^ (1 / 3 : ℝ))⌋₊ - 2 + 1

theorem result : NonConvergence LongTails.Setups.RelativeQuasiStrongRoot.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.lt_succ_iff] at hb
  have he : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [he]
  exact LongTails.Proofs.RelativeRootLowerBound.failure p hp (b 0) (hb 0) A

end LongTails.Theorems.RelativeQuasiStrongRootLowerBound
