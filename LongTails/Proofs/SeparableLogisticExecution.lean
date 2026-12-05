import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.Execution

open MeasureTheory OracleTemplate
open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Proofs.SeparableLogisticExecution

lemma loss_zero {p : Params} (D : Data p) : loss D 0 = Real.log 2 := by
  have hn : (p.n : ℝ) ≠ 0 := by exact_mod_cast p.n.ne_zero
  norm_num [loss, hn]

noncomputable def step {p : Params} (D : Data p) (η : ℝ) (w : Point p) : Point p :=
  w - η • gradient D w

noncomputable def stoppedStep {p : Params} (D : Data p) (η : ℝ) (w : Point p) : Point p :=
  if loss D w ≤ p.ε then w else step D η w

lemma execute_stopped (p : Params) (D : Instance p) (η : ℝ)
    (O : Oracle (Point p) (Point p × Bool)) (hO : spec.admissible p D O)
    (K : ℕ) (s : (gd p η).Seed) (ξ : (k : ℕ) → O.Seed k) :
    execute O (gd p η) (fun _ => K) s ξ = (stoppedStep D.val η)^[K] 0 := by
  classical
  rw [execute_eq_of_answer_eq O (answer D.val) (fun h q ω => hO h (0, q) ω), execute_iterate]
  change (fun w => if (answer D.val w).2 then w else step D.val η w)^[K] 0 = _
  congr 2
  funext w
  simp [answer, stoppedStep]

lemma stopped_reaches {p : Params} (D : Data p) (η : ℝ) {w : Point p} {m K : ℕ}
    (hm : m ≤ K) (hhit : loss D ((step D η)^[m] w) ≤ p.ε) :
    loss D ((stoppedStep D η)^[K] w) ≤ p.ε := by
  have stay (x : Point p) (hx : loss D x ≤ p.ε) (k : ℕ) :
      (stoppedStep D η)^[k] x = x :=
    Function.iterate_fixed (by simp [stoppedStep, hx]) k
  induction m generalizing w K with
  | zero => rwa [stay w hhit K]
  | succ m ih =>
    obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K ≠ 0)
    by_cases hw : loss D w ≤ p.ε
    · rwa [stay w hw _]
    · rw [Function.iterate_succ_apply, stoppedStep, ite_eq_right hw]
      exact ih (by omega) (by simpa only [Function.iterate_succ_apply] using hhit)

lemma stopped_of_miss {p : Params} (D : Data p) (η : ℝ) (K : ℕ)
    (hn : ∀ j < K, p.ε < loss D ((step D η)^[j] 0)) :
    (stoppedStep D η)^[K] 0 = (step D η)^[K] 0 := by
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (fun j hj => hn j (by omega)),
      stoppedStep, ite_eq_right (not_le_of_gt (hn K (Nat.lt_succ_self K)))]

end LongTails.Proofs.SeparableLogisticExecution
