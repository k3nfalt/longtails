import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparatorConstantStepWeight

noncomputable def lw (s : ℝ) : ℝ := Real.sigmoid (-s)

lemma lw_eq (s : ℝ) : lw s = 1 / (1 + Real.exp s) := by
  rw [lw, Real.sigmoid_def, neg_neg, one_div]

lemma lw_pos (s : ℝ) : 0 < lw s := Real.sigmoid_pos _

lemma lw_nonneg (s : ℝ) : 0 ≤ lw s := (lw_pos s).le

lemma lw_le_one (s : ℝ) : lw s ≤ 1 := Real.sigmoid_le_one _

lemma lw_zero : lw 0 = 1 / 2 := by rw [lw, neg_zero, Real.sigmoid_zero]; norm_num

lemma lw_neg (u : ℝ) : lw (-u) = 1 - lw u := by
  rw [lw, lw, neg_neg, Real.sigmoid_neg]
  ring

lemma lw_anti {u v : ℝ} (h : u ≤ v) : lw v ≤ lw u :=
  Real.sigmoid_monotone (by linarith)

lemma lw_le_exp (s : ℝ) : lw s ≤ Real.exp (-s) := by
  rw [lw_eq, Real.exp_neg, one_div]
  exact inv_anti₀ (Real.exp_pos s) (by linarith [Real.exp_pos s])

lemma lw_ge_exp {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) / 2 ≤ lw s := by
  rw [lw_eq, Real.exp_neg]
  have h1 : 1 ≤ Real.exp s := Real.one_le_exp hs
  have h0 := Real.exp_pos s
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  field_simp
  nlinarith

lemma lw_two : lw 2 ≤ 3 / 25 := by
  rw [lw_eq]
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have : (22 : ℝ) / 3 ≤ Real.exp 2 := by rw [h2]; nlinarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

lemma log_le_add {a u : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ u) : Real.log a ≤ u + a * lw u := by
  have ha0 : 0 < a := by linarith
  have hw := mul_nonneg ha0.le (lw_nonneg u)
  rcases le_or_gt (Real.log a) u with h | h
  · linarith
  · set w := Real.log a - u with hw_def
    have hwpos : 0 < w := by linarith
    have heu : Real.exp u * Real.exp w = a := by
      rw [← Real.exp_add, hw_def, add_sub_cancel, Real.exp_log ha0]
    have hew : Real.exp w ≤ a := by
      have := Real.one_le_exp hu
      nlinarith [Real.exp_pos w]
    have hkey : Real.exp w / 2 ≤ a * lw u := by
      rw [lw_eq]
      have hpos := Real.exp_pos u
      have hpw := Real.exp_pos w
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      nlinarith
    have h2w : w ≤ Real.exp w / 2 := by
      have h1 := Real.add_one_le_exp (w - Real.log 2)
      have hl2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
      have e2 : Real.exp (w - Real.log 2) = Real.exp w / 2 := by
        rw [Real.exp_sub, Real.exp_log (by norm_num)]
      rw [e2] at h1
      linarith
    linarith

lemma exp_cube {x : ℝ} (hx : 0 ≤ x) : x ^ 3 / 6 ≤ Real.exp x := by
  have := Real.pow_div_factorial_le_exp x hx 3
  simpa [Nat.factorial] using this

lemma mul_exp_neg_le (x : ℝ) : x * Real.exp (-x) ≤ Real.exp (-1) := by
  have h := Real.add_one_le_exp (x - 1)
  have e : Real.exp (x - 1) * Real.exp (-x) = Real.exp (-1) := by
    rw [← Real.exp_add]; ring_nf
  have hx := Real.exp_pos (-x)
  calc x * Real.exp (-x) ≤ Real.exp (x - 1) * Real.exp (-x) :=
        mul_le_mul_of_nonneg_right (by linarith) hx.le
    _ = _ := e

end LongTails.Proofs.SeparatorConstantStepWeight
