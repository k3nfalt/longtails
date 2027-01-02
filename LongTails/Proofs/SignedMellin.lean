import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

noncomputable section

open Real MeasureTheory intervalIntegral

namespace LongTails.Proofs.SignedMellin

def F (t y : ℝ) : ℝ :=
  (t-y) * log (t-y) + (t+y) * log (t+y) - 2*t * log t

def kernel (y x : ℝ) : ℝ := log (x-y) + log (x+y) - 2 * log x

lemma integ (a b y : ℝ) : IntervalIntegrable (kernel y) volume a b := by
  have h1 : IntervalIntegrable (fun x => log (x-y)) volume a b := by
    simpa using (intervalIntegrable_log' (a := a-y) (b := b-y)).comp_sub_right y
  have h2 : IntervalIntegrable (fun x => log (x+y)) volume a b := by
    simpa using (intervalIntegrable_log' (a := a+y) (b := b+y)).comp_add_right y
  exact (h1.add h2).sub (intervalIntegrable_log'.const_mul 2)

lemma primitive (a b y : ℝ) : (∫ x in a..b, kernel y x) = F b y - F a y := by
  have h1 : IntervalIntegrable (fun x => log (x-y)) volume a b := by
    simpa using (intervalIntegrable_log' (a := a-y) (b := b-y)).comp_sub_right y
  have h2 : IntervalIntegrable (fun x => log (x+y)) volume a b := by
    simpa using (intervalIntegrable_log' (a := a+y) (b := b+y)).comp_add_right y
  unfold kernel F
  rw [integral_sub (h1.add h2) (intervalIntegrable_log'.const_mul 2), integral_add h1 h2,
    intervalIntegral.integral_const_mul, integral_comp_sub_right log, integral_comp_add_right log,
    integral_log, integral_log, integral_log]
  ring

lemma kernel_eq {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hn : x ≠ y) :
    kernel y x = log (1 - y^2 * (x^2)⁻¹) := by
  rw [show 1 - y^2 * (x^2)⁻¹ = (x-y)*(x+y)/x^2 by field_simp; ring,
    log_div (mul_ne_zero (sub_ne_zero.mpr hn) (by positivity)) (by positivity),
    log_mul (sub_ne_zero.mpr hn) (by positivity), log_pow, Nat.cast_ofNat]
  rfl

lemma low {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x - t ≤ x * (log x - log t) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; linarith
  have hp := one_sub_inv_le_log_of_pos (div_pos h ht)
  rw [log_div h.ne' ht.ne', inv_div] at hp
  have hu := mul_le_mul_of_nonneg_left hp h.le
  rwa [mul_sub x 1, mul_one, mul_div_cancel₀ _ h.ne'] at hu

lemma high {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    t * (x * (log x - log t)) ≤ x * (x - t) := by
  rcases hx.eq_or_lt with h|h
  · rw [← h]; simp
  have hp := log_le_sub_one_of_pos (div_pos h ht)
  rw [log_div h.ne' ht.ne'] at hp
  have hu := mul_le_mul_of_nonneg_left hp ht.le
  rw [mul_sub t (x/t), mul_div_cancel₀ _ ht.ne', mul_one] at hu
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu h.le

lemma small {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) (h : y ≤ t) :
    0 ≤ F t y ∧ t * F t y ≤ 2*y^2 := by
  have hm := sub_nonneg.mpr h
  have hp := add_nonneg ht.le hy
  unfold F
  constructor
  · linarith [low hm ht, low hp ht]
  · linarith [high hm ht, high hp ht]

lemma large {t y : ℝ} (ht : 0 < t) (h : t ≤ y) :
    2*t * (log (t+y) - log t) ≤ F t y ∧
    F t y ≤ 2*t * (log (t+y) - log t) + 2*t := by
  have hm := sub_nonneg.mpr h
  have hp : 0 < t + y := by linarith
  have hn : (y-t) * (log (y-t) - log (t+y)) ≤ 0 := by
    rcases hm.eq_or_lt with h0|h0
    · rw [← h0, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr
      (log_le_log h0 (by linarith)))
  unfold F
  rw [← neg_sub y t, log_neg_eq_log]
  constructor <;> linarith [low hm hp]

lemma pos {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) : 0 ≤ F t y := by
  rcases le_total y t with h|h
  · exact (small ht hy h).1
  exact (mul_nonneg (by positivity) (sub_nonneg.mpr
    (log_le_log ht (le_add_of_nonneg_right hy)))).trans (large ht h).1

lemma telescope {t y : ℝ} (ht : 0 < t) (h : t ≤ y) :
    2 * F t y ≤ F (2*t) y + 12*t := by
  have hb := (large ht h).2
  have hp : 0 < 2*t := by positivity
  rcases le_total (2*t) y with ha | ha
  · have hc := (large hp ha).1
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) ht.ne'] at hc
    have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hj := log_le_log (by linarith : 0 < t+y) (by linarith : t+y ≤ 2*t+y)
    linarith [mul_le_mul_of_nonneg_left hu ht.le, mul_le_mul_of_nonneg_left hj ht.le]
  · have hj := log_le_log (by linarith : 0 < t+y) (by linarith : t+y ≤ 3*t)
    rw [log_mul (by norm_num : (3:ℝ) ≠ 0) ht.ne'] at hj
    have hu : log 3 ≤ 2 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
    have hk : log (t+y) - log t ≤ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left hk ht.le, pos hp (ht.le.trans h)]

lemma initial {y M : ℝ} (hy : 0 ≤ y) (hM : 1 ≤ M) (h : y ≤ M) :
    F 1 y ≤ 4 + 2 * log M := by
  rcases le_total y 1 with hs|hs
  · have h1 := (small zero_lt_one hy hs).2
    nlinarith [log_nonneg hM]
  · have hj := log_le_log (by linarith : 0 < 1+y) (by linarith : 1+y ≤ 2*M)
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by linarith)] at hj
    have h1 := (large zero_lt_one hs).2
    rw [log_one] at h1
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

end LongTails.Proofs.SignedMellin
