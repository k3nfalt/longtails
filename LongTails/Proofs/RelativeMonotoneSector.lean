import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

open scoped Real ComplexConjugate

noncomputable section

namespace LongTails.Proofs.RelativeMonotone

def symbol (p : ℝ) (z : ℂ) : ℂ := -((1 - z) ^ (p : ℂ)) / z

def angle (p : ℝ) : ℝ := (1 - p) * (π / 2)

open Complex in
lemma symbol_polar {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : ‖z‖ = 1) :
    symbol p z = ↑(‖1 - z‖ ^ p) * exp (↑((p - 2) * arg (1 - z)) * I) := by
  by_cases hw : 1 - z = 0
  · simp [symbol, hw, hp.ne', Real.zero_rpow]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have hconj : z * conj z = 1 := by rw [mul_conj', hz]; norm_num
  let t := arg (1 - z)
  have he : exp ((t : ℂ) * I) = -z * exp (-((t : ℂ) * I)) := by
    apply mul_left_cancel₀ (show (‖1 - z‖ : ℂ) ≠ 0 by exact_mod_cast norm_ne_zero_iff.mpr hw)
    rw [← mul_assoc, mul_comm _ (-z), mul_assoc]
    have h := norm_mul_exp_arg_mul_I (1 - z)
    change _ * exp ((t : ℂ) * I) = 1 - z at h
    rw [h, show -((t : ℂ) * I) = conj ((t : ℂ) * I) by simp, exp_conj,
      show (‖1 - z‖ : ℂ) = conj (‖1 - z‖ : ℂ) from (conj_ofReal _).symm,
      ← map_mul, h, map_sub, map_one]
    linear_combination -hconj
  unfold symbol
  rw [cpow_ofReal, ← exp_ofReal_mul_I, div_eq_iff hz0]
  have ht : exp (↑((p - 2) * t) * I) =
      exp (↑(t * p) * I) * exp (-((t : ℂ) * I)) * exp (-((t : ℂ) * I)) := by
    rw [← exp_add, ← exp_add]
    push_cast
    congr 1
    ring
  change -(↑(‖1 - z‖ ^ p) * exp (↑(t * p) * I)) =
    ↑(‖1 - z‖ ^ p) * exp (↑((p - 2) * t) * I) * z
  rw [ht]
  have hi : -z * exp (-((t : ℂ) * I)) * exp (-((t : ℂ) * I)) = 1 := by
    rw [← he, ← exp_add, add_neg_cancel, exp_zero]
  linear_combination (↑(‖1 - z‖ ^ p) * exp (↑(t * p) * I)) * hi

lemma rotated_angle {p t : ℝ} (hp : 0 < p) (hp' : p < 1) (ht : |t| ≤ π / 2) :
    |(p - 2) * t + (if 0 ≤ t then angle p else -angle p)| ≤ π / 2 := by
  unfold angle
  rw [abs_le] at ht ⊢
  split <;> constructor <;> nlinarith [Real.pi_pos]

def rotation (p : ℝ) (z : ℂ) : ℝ :=
  if 0 ≤ (1 - z).arg then angle p else -angle p

def trueSymbol (p : ℝ) (z : ℂ) : ℂ :=
  symbol p z * Complex.exp (↑(rotation p z) * Complex.I) / ↑(Real.cos (angle p))

lemma cos_pos {p : ℝ} (hp : 0 < p) (hp' : p < 1) : 0 < Real.cos (angle p) := by
  apply Real.cos_pos_of_mem_Ioo
  unfold angle
  constructor <;> nlinarith [Real.pi_pos]

open Complex in
lemma trueSymbol_re {p : ℝ} (hp : 0 < p) (hp' : p < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ (trueSymbol p z).re := by
  have ht : |arg (1 - z)| ≤ π / 2 := by
    apply abs_arg_le_pi_div_two_iff.mpr
    simp only [sub_re, one_re]
    linarith [re_le_norm z]
  have h := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
    (abs_le.mp (rotated_angle hp hp' ht)).1 (abs_le.mp (rotated_angle hp hp' ht)).2
  rw [trueSymbol, symbol_polar hp hz, mul_assoc, ← exp_add, ← add_mul, ← ofReal_add,
    div_ofReal_re, re_ofReal_mul, exp_ofReal_mul_I_re]
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) h) (cos_pos hp hp').le

lemma symbol_norm {p : ℝ} (hp : 0 < p) (hp' : p < 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖symbol p z‖ ≤ 2 := by
  rw [symbol, norm_div, norm_neg, Complex.norm_cpow_real, hz, div_one]
  calc
    _ ≤ (2 : ℝ) ^ p := Real.rpow_le_rpow (norm_nonneg _) (by
      simpa [hz, one_add_one_eq_two] using norm_sub_le (1 : ℂ) z) hp.le
    _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hp'.le
    _ = 2 := Real.rpow_one _

open Complex in
lemma trueSymbol_norm {p : ℝ} (hp : 0 < p) (hp' : p < 1) (z : ℂ) :
    ‖trueSymbol p z‖ = ‖symbol p z‖ / Real.cos (angle p) := by
  rw [trueSymbol, norm_div, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_pos (cos_pos hp hp')]

open Complex in
lemma symbol_error {p : ℝ} (hp : 0 < p) (hp' : p < 1) (z : ℂ) :
    ‖symbol p z - trueSymbol p z‖ = Real.sin (angle p) * ‖trueSymbol p z‖ := by
  have hc := cos_pos hp hp'
  have hs : 0 ≤ Real.sin (angle p) := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi <;> unfold angle <;> nlinarith [Real.pi_pos]
  have hr : Real.cos (rotation p z) = Real.cos (angle p) := by
    unfold rotation
    split <;> simp
  have hi : |Real.sin (rotation p z)| = Real.sin (angle p) := by
    unfold rotation
    split <;> simp [abs_of_nonneg hs]
  rw [trueSymbol_norm hp hp', trueSymbol, exp_ofReal_mul_I, hr, sub_div' (ofReal_ne_zero.mpr hc.ne')]
  rw [mul_add, sub_add_cancel_left, norm_div, norm_neg, norm_mul, norm_mul, norm_I,
    norm_real, Real.norm_eq_abs, hi, norm_real, Real.norm_eq_abs, abs_of_pos hc]
  ring
end LongTails.Proofs.RelativeMonotone
