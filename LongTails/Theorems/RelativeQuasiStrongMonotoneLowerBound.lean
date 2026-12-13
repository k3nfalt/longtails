import LongTails.TemplateLowerBound
import LongTails.Setups.RelativeQuasiStrongMonotone
import LongTails.Proofs.RelativeMintyLowerBound

namespace LongTails.Theorems.RelativeQuasiStrongMonotoneLowerBound

open OracleTemplate

noncomputable def budget :
    (let S := LongTails.Setups.RelativeQuasiStrongMonotone.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊(p.d * p.α ^ 2 : ℝ) ^ (1 / 3 : ℝ) / 128⌋₊

theorem result : NonConvergence LongTails.Setups.RelativeQuasiStrongMonotone.spec budget := by
  intro p hp A _ b hb
  have eq : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [eq]
  exact LongTails.Proofs.RelativeMintyLowerBound.exists_failure p hp (b 0) (hb 0) A

end LongTails.Theorems.RelativeQuasiStrongMonotoneLowerBound
