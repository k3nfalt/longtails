import LongTails.Proofs.SeparableLogisticSquare
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticFiring

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma sigmoid_neg_le_exp (t : ℝ) : Real.sigmoid (-t) ≤ Real.exp (-t) := by
  rw [Real.sigmoid_def, neg_neg, Real.exp_neg, ← one_div, ← one_div]
  exact one_div_le_one_div_of_le (Real.exp_pos _) (by linarith)

end LongTails.Proofs.SeparableLogisticFiring
