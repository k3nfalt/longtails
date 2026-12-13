import LongTails.TemplateLowerBound
import LongTails.Setups.ParallelRelativeMonotone
import LongTails.Proofs.RelativeParallelExecution

namespace LongTails.Theorems.ParallelRelativeMonotoneLowerBound

open OracleTemplate
open scoped Real

noncomputable def budget :
    (let S := LongTails.Setups.ParallelRelativeMonotone.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun q _ => ⌊(q.L * q.R * q.p / (40 * q.ε)) ^ (1 / q.p) / 2⌋₊

theorem result : NonConvergence LongTails.Setups.ParallelRelativeMonotone.spec budget := by
  intro q hq A _ b hb
  have heq : b = fun _ => b (0 : Fin 1) :=
    funext fun i => congrArg b (@Subsingleton.elim (Fin 1) _ i 0)
  rw [heq]
  exact LongTails.Proofs.RelativeParallelExecution.failure q hq
    (b (0 : Fin 1)) (hb (0 : Fin 1)) A

end LongTails.Theorems.ParallelRelativeMonotoneLowerBound
