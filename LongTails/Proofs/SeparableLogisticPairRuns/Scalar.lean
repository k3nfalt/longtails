import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

noncomputable def wt (x : ℝ) : ℝ := 1 / (1 + exp x)

lemma wt_pos (x : ℝ) : 0 < wt x := by unfold wt; positivity

lemma wt_lt_one (x : ℝ) : wt x < 1 := by
  unfold wt
  rw [div_lt_one (by positivity)]
  linarith [exp_pos x]

lemma wt_anti {x y : ℝ} (h : x ≤ y) : wt y ≤ wt x := by
  unfold wt
  exact one_div_le_one_div_of_le (by positivity) (by linarith [exp_le_exp.mpr h])

lemma wt_le_exp (x : ℝ) : wt x ≤ exp (-x) := by
  unfold wt
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos x) (by linarith)

lemma wt_compl (x : ℝ) : 1 - wt x = wt (-x) := by
  unfold wt
  rw [exp_neg]
  have := exp_pos x
  field_simp
  ring

lemma mul_wt_le (x : ℝ) : x * wt x ≤ 1 := by
  unfold wt
  rw [mul_one_div, div_le_one (by positivity)]
  linarith [add_one_le_exp x]

end LongTails.Proofs.SeparableLogisticPairRuns
