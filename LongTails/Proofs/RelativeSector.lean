module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

@[expose] public section

open scoped ComplexConjugate Real

namespace LongTails.Proofs.RelativeSector

noncomputable section

def offset (p : ℝ) (z : ℂ) := -((1 - z) ^ (p : ℂ)) / z

lemma offset_norm {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖offset p z‖ ≤ 2 := by
  rw [offset, norm_div, norm_neg, hz, div_one, Complex.norm_cpow_real]
  have h : ‖1 - z‖ ≤ 2 := by simpa [hz, one_add_one_eq_two] using norm_sub_le (1 : ℂ) z
  exact (Real.rpow_le_rpow (norm_nonneg _) h hp.le).trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hp1)

lemma offset_re {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) {z : ℂ} (hz : ‖z‖ = 1) :
    -Real.cos (p * π / 2) * ‖offset p z‖ ≤ (offset p z).re := by
  let y := 1 - z
  by_cases hy : y = 0
  · have h : offset p z = 0 := by
      simp [offset, show 1 - z = 0 from hy, hp.ne']
    simp [h]
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; norm_num)
  have he : conj y = -y / z := by
    rw [div_eq_mul_inv, Complex.inv_eq_conj hz]
    have hc : z * conj z = 1 := by simp [Complex.mul_conj', hz]
    simp only [y, map_sub, map_one]
    linear_combination -hc
  let u := Complex.log y * (p : ℂ) + conj (Complex.log y) - Complex.log y
  have hoff : offset p z = Complex.exp u := by
    dsimp only [u]
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_conj,
      Complex.exp_log hy, he, ← Complex.cpow_def_of_ne_zero hy]
    change -(y ^ (p : ℂ)) / z = _
    field_simp
  have hu : u.im = (p - 2) * y.arg := by
    simp [u, Complex.mul_im, Complex.log_im]
    ring
  have ha : |y.arg| ≤ π / 2 := by
    apply Complex.abs_arg_le_pi_div_two_iff.mpr
    simp only [y, Complex.sub_re, Complex.one_re]
    linarith [Complex.re_le_norm z]
  have hb : |u.im| ≤ π - p * π / 2 := by
    rw [hu, abs_mul, abs_of_nonpos (by linarith : p - 2 ≤ 0)]
    nlinarith
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg u.im)
    (show π - p * π / 2 ≤ π by nlinarith [Real.pi_pos]) hb
  rw [Real.cos_abs, Real.cos_pi_sub] at hc
  rw [hoff, Complex.exp_re, Complex.norm_exp, mul_comm]
  exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le

private lemma norm_sq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

lemma realize (v : ℂ) {s β : ℝ} (hs : 0 < s) (hb : 0 ≤ β) (hcircle : s ^ 2 + β ^ 2 = 1)
    (hv : -β * ‖v‖ ≤ v.re) :
    ∃ a : ℂ, 0 ≤ a.re ∧ ‖a‖ ≤ ‖v‖ / s ∧ ‖v - a‖ ≤ β * ‖a‖ := by
  by_cases h : 0 ≤ v.re
  · refine ⟨v, h, (le_div_iff₀ hs).mpr ?_, by simpa using mul_nonneg hb (norm_nonneg v)⟩
    exact mul_le_of_le_one_right (norm_nonneg _) (by nlinarith [sq_nonneg β])
  have hr : v.re ^ 2 ≤ (β * ‖v‖) ^ 2 := by
    rw [← neg_sq v.re]
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2
  have hi : s * ‖v‖ ≤ |v.im| := by
    apply le_of_sq_le_sq _ (abs_nonneg _)
    rw [sq_abs, mul_pow]
    rw [mul_pow] at hr
    nlinarith only [hr, norm_sq v, congrArg (· * ‖v‖ ^ 2) hcircle]
  let r := ‖v‖ / s
  have hr0 : 0 ≤ r := div_nonneg (norm_nonneg _) hs.le
  have he : s * r = ‖v‖ := mul_div_cancel₀ _ hs.ne'
  let t := if 0 ≤ v.im then r else -r
  have ht : |t| = r := by unfold t; split <;> simp [abs_of_nonneg hr0]
  have hprod : v.im * t = |v.im| * r := by
    unfold t
    split
    · rw [abs_of_nonneg (by assumption)]
    · rw [abs_of_neg (by linarith)]
      ring
  have hi' : ‖v‖ ^ 2 ≤ v.im * t := by
    rw [hprod]
    calc
      _ = s * ‖v‖ * r := by linear_combination -‖v‖ * he
      _ ≤ _ := mul_le_mul_of_nonneg_right hi hr0
  let a : ℂ := ⟨0, t⟩
  have ha : ‖a‖ = r := by
    rw [← ht]
    apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
    simp [norm_sq, a]
  refine ⟨a, le_rfl, ha.le, ?_⟩
  rw [ha]
  apply le_of_sq_le_sq _ (mul_nonneg hb hr0)
  rw [norm_sq, Complex.sub_re, Complex.sub_im, mul_pow]
  change (v.re - 0) ^ 2 + (v.im - t) ^ 2 ≤ _
  have ht2 : t ^ 2 = r ^ 2 := by rw [← sq_abs, ht]
  nlinarith only [norm_sq v, hi', ht2, congrArg (· ^ 2) he, congrArg (· * r ^ 2) hcircle]

end

end LongTails.Proofs.RelativeSector
