import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Algorithms.GradedEnvelope
import Mathlib.Tactic

namespace LongTails.Proofs.GradedEnvelope

open LongTails.Algorithms.GradedEnvelope

lemma weight_bounds {b : ℝ} (hb : 1 ≤ b) :
    0 < weight b ∧ weight b ≤ 1 / 2 ∧ 0 < radiusSq b ∧
    radiusSq b ≤ 1 / 32 ∧ 16 * radiusSq b ≤ weight b := by
  have hb0 : 0 < b := by linarith
  unfold weight radiusSq
  refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  · field_simp
    norm_num

lemma scale_pos {L b : ℝ} (hL : 0 < L) (hb : 1 ≤ b) (i : ℕ) :
    0 < scale L b i := by
  have : 0 < b := by linarith
  unfold scale
  positivity

lemma scale_succ {b : ℝ} (L : ℝ) (hb : 1 ≤ b) (i : ℕ) :
    scale L b i = b ^ 2 * scale L b (i + 1) := by
  have : 0 < b := by linarith
  unfold scale
  rw [pow_succ (b ^ 2)]
  field_simp

lemma request_bounds {b e : ℝ} (hb : 1 ≤ b) (he : 0 < e) (n : ℕ) :
    0 < request b e n ∧ request b e n ≤ 1 := by
  have ht := (weight_bounds hb).1
  unfold request slack
  exact ⟨lt_min (by norm_num) (by positivity), min_le_left _ _⟩

lemma initial_slack {b e : ℝ} (hb : 1 ≤ b) (he : 0 < e) :
    4 * b ^ 2 ≤ radiusSq b * slack b e (steps b e) := by
  have hb0 : 0 < b := by linarith
  have ht := (weight_bounds hb).1
  have hr : 0 < 1 + weight b / 2 := by positivity
  have hlog : 1 ≤ 5 * b * Real.log (1 + weight b / 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos hr)
      (by positivity))
    unfold weight
    field_simp
    nlinarith
  have hle : 128 * b ^ 3 / e ≤ (1 + weight b / 2) ^ steps b e := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    apply le_of_mul_le_mul_left _ (show 0 < 5 * b by positivity)
    have hc : 5 * b * Real.log (128 * b ^ 3 / e) ≤ (steps b e : ℝ) := Nat.le_ceil _
    linarith only [hc, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (steps b e) : (0 : ℝ) ≤ _)]
  rw [div_le_iff₀ he] at hle
  rw [radiusSq, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity), slack]
  linarith

lemma step_cost {b e : ℝ} (hb : 1 ≤ b) (he : 0 < e) (he1 : e ≤ 1) :
    (steps b e : ℝ) + 4 * (1 + 4 * b) / e ≤ b * (46 + 15 * Real.log b) / e := by
  have hb0 : 0 < b := by linarith
  have hl := Real.log_nonneg hb
  have h128 : 1 ≤ Real.log 128 ∧ Real.log 128 ≤ 5 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    norm_num
    constructor <;> linarith [Real.log_two_lt_d9, Real.log_two_gt_d9]
  have hlow : 1 ≤ 128 * b ^ 3 / e := by
    rw [le_div_iff₀ he]
    linarith [one_le_pow₀ hb (n := 3)]
  have hc : (steps b e : ℝ) ≤ 5 * b * Real.log (128 * b ^ 3 / e) + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg (by positivity) (Real.log_nonneg hlow))).le
  rw [Real.log_div (by positivity) he.ne', Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hc
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [Real.log_inv] at hinv
  have hlog : e * (-Real.log e) ≤ 1 - e := by
    have hi := mul_le_mul_of_nonneg_left hinv he.le
    rw [mul_sub, mul_inv_cancel₀ he.ne'] at hi
    linarith
  rw [← le_sub_iff_add_le, ← sub_div, le_div_iff₀ he]
  norm_num at hc
  linarith only [mul_le_mul_of_nonneg_right hc he.le,
    mul_le_mul_of_nonneg_right h128.2 hb0.le,
    mul_le_mul_of_nonneg_right h128.1 (mul_nonneg hb0.le (sub_nonneg.mpr he1)),
    mul_le_mul_of_nonneg_left hlog hb0.le, mul_le_mul_of_nonneg_left he1 hb0.le,
    mul_le_mul_of_nonneg_left he1 (mul_nonneg hb0.le hl), mul_nonneg hb0.le hl, hb, he1]

lemma work_bound {b e M : ℝ} (hb : 1 ≤ b) (he : 0 < e) (hM : 0 ≤ M)
    {cost : ℝ → ℕ} (hc : ∀ δ, 0 < δ → δ ≤ 1 → (cost δ : ℝ) ≤ M / δ)
    (n : ℕ) :
    (work cost b e n : ℝ) ≤ M * (n + 4 * (1 + 4 * b) / e -
      4 * (1 + 4 * b) / slack b e n) := by
  have hb0 : 0 < b := by linarith
  have ht := (weight_bounds hb).1
  induction n with
  | zero => simp [work, slack]
  | succ n ih =>
      have hr := request_bounds hb he n
      have hp : 0 < slack b e n := by unfold slack; positivity
      have hu : M / request b e n ≤ M * (1 + 4 / slack b e n) := by
        unfold request
        rcases le_total 1 (slack b e n / 4) with h | h
        · rw [min_eq_left h, div_one, mul_add, mul_one]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right h, div_div_eq_mul_div, mul_add, mul_one, ← mul_div_assoc]
          exact le_add_of_nonneg_left hM
      have hid : 4 * (1 + 4 * b) / slack b e (n + 1) + 4 / slack b e n =
          4 * (1 + 4 * b) / slack b e n := by
        rw [show slack b e (n + 1) = slack b e n * (1 + weight b / 2) by
          unfold slack; rw [pow_succ]; ring]
        unfold weight
        field_simp
        ring
      rw [work, Nat.cast_add, Nat.cast_succ]
      linarith only [ih, (hc _ hr.1 hr.2).trans hu, congrArg (M * ·) hid]

lemma calls_bound {b : ℝ} (hb : 1 ≤ b) (i : ℕ) :
    ∀ e, 0 < e → e ≤ 1 →
      (calls b i e : ℝ) ≤ (b * (46 + 15 * Real.log b)) ^ i / e := by
  have hb0 : 0 < b := by linarith
  have hl := Real.log_nonneg hb
  induction i with
  | zero =>
      intro e he he1
      simpa [calls] using (one_le_div he).mpr he1
  | succ i ih =>
      intro e he he1
      let M := b * (46 + 15 * Real.log b)
      have hm : 0 ≤ M := by unfold M; positivity
      have hs : 0 < slack b e (steps b e) := by
        have := (weight_bounds hb).1
        unfold slack
        positivity
      rw [calls, pow_succ, mul_div_assoc]
      apply le_trans (work_bound hb he (pow_nonneg hm i) ih _)
      exact mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans
        (step_cost hb he he1)) (pow_nonneg hm i)

lemma total_bound {b : ℝ} (hb : 1 ≤ b) (i : ℕ) :
    (total b i : ℝ) ≤ 2 * (b * (46 + 15 * Real.log b)) ^ i := by
  have hb0 : 0 < b := by linarith
  have hl := Real.log_nonneg hb
  have hm : 2 ≤ b * (46 + 15 * Real.log b) := by nlinarith
  induction i with
  | zero => simp [total]
  | succ i ih =>
      have hc := calls_bound hb (i + 1) 1 (by norm_num) le_rfl
      rw [div_one, pow_succ] at hc
      rw [total, Nat.cast_add, pow_succ]
      linarith only [ih, hc, mul_le_mul_of_nonneg_left hm
        (show 0 ≤ (b * (46 + 15 * Real.log b)) ^ i by positivity)]

end LongTails.Proofs.GradedEnvelope
