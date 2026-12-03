import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.CorruptedSharpPotential

noncomputable def energy (d a : ℝ) := (d + a / 2) ^ 2 / a

lemma dominates {d a : ℝ} (ha : 0 < a) : d ≤ energy d a := by
  unfold energy
  rw [le_div_iff₀ ha]
  nlinarith [sq_nonneg d, sq_nonneg a]

lemma grow_good {d e a : ℝ} (ha : 0 < a) (he : 0 ≤ e)
    (hd : 15 * a / 64 ≤ d - e) :
    energy e (2 * a) ≤ (19 / 20) * energy d a := by
  have hx : 0 ≤ d + a / 2 := by linarith
  have h : 47 * (e + a) ≤ 64 * (d + a / 2) := by linarith
  have hs := (sq_le_sq₀ (show 0 ≤ 47 * (e + a) by positivity) (by positivity)).2 h
  unfold energy
  field_simp
  nlinarith [sq_nonneg (d+a/2)]

lemma shrink_good {d a : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (hb : d ≤ 19 * a / 64) :
    energy d (a / 2) ≤ (19 / 20) * energy d a := by
  have h : 51 * (d + a / 4) ≤ 35 * (d + a / 2) := by linarith
  have hs := (sq_le_sq₀ (show 0 ≤ 51 * (d + a / 4) by positivity) (by positivity)).2 h
  unfold energy
  field_simp
  nlinarith [sq_nonneg (d+a/2)]

lemma shrink_any {d a : ℝ} (ha : 0 < a) (hd : 0 ≤ d) :
    energy d (a / 2) ≤ 2 * energy d a := by
  unfold energy
  field_simp
  nlinarith [mul_nonneg ha.le hd, sq_nonneg a]

lemma grow_any {d e a b : ℝ} (ha : 0 < a) (hd : 0 ≤ d) (he : 0 ≤ e) (hb : 0 ≤ b)
    (hstep : e ≤ d + a*(1+b)/64) :
    energy e (2*a) ≤ 2 * (1+(1+b)/64)^2 * energy d a := by
  have h : e+a ≤ 2*(1+(1+b)/64)*(d+a/2) := by nlinarith [mul_nonneg hd hb]
  have hs := (sq_le_sq₀ (show 0 ≤ e+a by positivity) (by positivity)).2 h
  unfold energy
  field_simp
  nlinarith only [hs]

lemma dirty_factor {b : ℝ} (hb : 1 ≤ b) :
    2 * (1+(1+b)/64)^2 ≤ Real.exp (2*b-1/20) := by
  have h₁ := Real.add_one_le_exp ((1+b)/64)
  have hs := pow_le_pow_left₀ (show 0 ≤ 1+(1+b)/64 by linarith)
    (by linarith only [h₁] : 1+(1+b)/64 ≤ Real.exp ((1+b)/64)) 2
  have ht := mul_le_mul (show (2:ℝ) ≤ Real.exp 1 by linarith [Real.add_one_le_exp (1:ℝ)]) hs
    (sq_nonneg _) (Real.exp_pos 1).le
  rw [sq (Real.exp _), ← Real.exp_add, ← Real.exp_add] at ht
  exact ht.trans (Real.exp_le_exp.mpr (by linarith))

lemma good_factor {b : ℝ} (hb : 0 ≤ b) : (19:ℝ)/20 ≤ Real.exp (2*b-1/20) := by
  linarith only [Real.add_one_le_exp (2*b-1/20), hb]

lemma initial_bound {e a b : ℝ} (ha : 0 < a) (he : 0 ≤ e) (hb : 0 ≤ b)
    (h : e ≤ a*(1+b)/64) : energy e a ≤ a * Real.exp (2*b) := by
  have h₁ : e+a/2 ≤ a*(1+b) := by nlinarith [mul_nonneg ha.le hb]
  have h₂ := (sq_le_sq₀ (show 0 ≤ e+a/2 by positivity) (by positivity)).2 h₁
  have h₃ := pow_le_pow_left₀ (show 0 ≤ 1+b by linarith)
    (by linarith only [Real.add_one_le_exp b] : 1+b ≤ Real.exp b) 2
  rw [sq (Real.exp b), ← Real.exp_add, ← two_mul] at h₃
  unfold energy
  rw [div_le_iff₀ ha]
  nlinarith only [h₂, mul_le_mul_of_nonneg_left h₃ (sq_nonneg a)]

end LongTails.Proofs.CorruptedSharpPotential
