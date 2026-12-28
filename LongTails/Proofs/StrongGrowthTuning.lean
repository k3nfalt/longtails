import LongTails.Algorithms.StrongGrowthConfidence

open OracleTemplate

namespace LongTails.Proofs.StrongGrowthTuning

open LongTails.Setups.StrongGrowthConfidence LongTails.Algorithms.StrongGrowthConfidence

noncomputable section

def intensity (q : Params) := 1 + Real.log (16 / q.δ) / (schedule q).n

def tolerance (q : Params) :=
  Real.exp (-(2 ^ 21 * intensity q) / (schedule q).k) / 4

lemma intensity_ge {q : Params} (hv : spec.valid q) : 1 ≤ intensity q := by
  obtain ⟨-, -, -, hd, hd', -⟩ := hv
  have h := Real.log_nonneg (show 1 ≤ 16 / q.δ from (one_le_div hd).mpr (by linarith))
  exact le_add_of_nonneg_right (by positivity)

lemma k_pos (q : Params) : 0 < (schedule q).k := by
  unfold schedule
  dsimp
  positivity

lemma b_pos (q : Params) : 0 < (schedule q).b := by
  unfold schedule
  dsimp
  positivity

lemma tol_bounds {q : Params} (hv : spec.valid q) : 0 < tolerance q ∧ tolerance q ≤ 1 := by
  have hu : 0 ≤ intensity q := zero_le_one.trans (intensity_ge hv)
  unfold tolerance
  have he := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show 0 ≤ 2 ^ 21 * intensity q by positivity))
      (Nat.cast_nonneg (schedule q).k))
  exact ⟨by positivity, by linarith⟩

lemma tail_rate (q : Params) :
    (2 * Real.sqrt (tolerance q)) ^ (schedule q).k =
      Real.exp (-(2 ^ 20 * intensity q)) := by
  have hk : (0 : ℝ) < (schedule q).k := by exact_mod_cast k_pos q
  have he : 2 * Real.sqrt (tolerance q) =
      Real.exp (-(2 ^ 20 * intensity q) / (schedule q).k) := by
    apply le_antisymm
    all_goals
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (show 0 ≤ tolerance q by unfold tolerance; positivity),
        ← Real.exp_nat_mul]
      unfold tolerance
      rw [show (2 : ℕ) * (-(2 ^ 20 * intensity q) / (schedule q).k) =
        -(2 ^ 21 * intensity q) / (schedule q).k by push_cast; ring]
      linarith
  rw [he, ← Real.exp_nat_mul, mul_div_cancel₀ _ hk.ne']

lemma log_strength {B : ℝ} (hB : 0 < B) :
    1 ≤ (1 + B) * Real.log (1 + 1 / B) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < (1 + 1 / B)⁻¹ by positivity)
  rw [Real.log_inv, show (1 + 1 / B)⁻¹ = B / (1 + B) by field_simp; ring] at h
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ 1 + B by positivity)
  rw [sub_mul, div_mul_cancel₀ _ (by positivity)] at hh
  linarith

lemma batch_strength {B b : ℝ} (hB : 0 < B) (hb : 1 + 2 ^ 30 * B ≤ b) :
    (1 + B) * Real.log (1 + 1 / B) ≤ 32 * Real.log (b / (2 ^ 20 * B)) := by
  have hp : 0 < b := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)
  rw [Real.log_inv] at h₁
  have h₂ : 2 ≤ b / (2 ^ 20 * B) := by rw [le_div_iff₀ (by positivity)]; linarith
  have h₃ := Real.log_le_log (by norm_num) h₂
  have h₄ := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / B by positivity)
  have h₅ := mul_le_mul_of_nonneg_right h₄ hB.le
  rw [add_sub_cancel_left, div_mul_cancel₀ _ hB.ne'] at h₅
  have h₆ := Real.log_le_log (by positivity : 0 < 1 + 1 / B)
    (show 1 + 1 / B ≤ 2 ^ 20 * (b / (2 ^ 20 * B)) by field_simp; linarith)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at h₆
  push_cast at h₆
  linarith

lemma enough_samples {q : Params} (hv : spec.valid q) :
    2 ^ 18 * q.B ≤ (schedule q).b * tolerance q := by
  obtain ⟨-, hB, -, hd, hd', -⟩ := hv
  rcases hB.eq_or_lt with hz | hp
  · rw [← hz, mul_zero]
    unfold tolerance
    positivity
  let s := schedule q
  let D := Real.log (1 + 1 / q.B)
  let J := (1 + q.B) * D
  let ℓ := Real.log (16 / q.δ)
  have hJ : 1 ≤ J := log_strength hp
  have hn : (0 : ℝ) < s.n := by exact_mod_cast s.hn
  have hk : (0 : ℝ) < s.k := by exact_mod_cast k_pos q
  have hb : 1 + 2 ^ 30 * q.B ≤ (s.b : ℝ) := by
    change 1 + 2 ^ 30 * q.B ≤ ((1 + ⌈2 ^ 30 * q.B⌉₊ : ℕ) : ℝ)
    push_cast
    exact add_le_add_right (Nat.le_ceil _) _
  have h₁ : (2 : ℝ) ^ 26 * (1 + ℓ / s.n / J) ≤ s.k := by
    rw [div_div, show s.n * J = s.n * (1 + q.B) * D by unfold J; ring]
    change _ ≤ ((2 ^ 26 * (1 + ⌈ℓ / (s.n * (1 + q.B) * D)⌉₊) : ℕ) : ℝ)
    push_cast
    norm_num
    exact Nat.le_ceil _
  have hJp : 0 < J := by linarith
  have h₂ := mul_le_mul_of_nonneg_right h₁ hJp.le
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ hJp.ne'] at h₂
  have h₃ : J ≤ 32 * Real.log ((s.b : ℝ) / (2 ^ 20 * q.B)) := batch_strength hp hb
  have h₄ : 2 ^ 21 * intensity q / s.k ≤ Real.log ((s.b : ℝ) / (2 ^ 20 * q.B)) := by
    rw [div_le_iff₀ hk]
    change 2 ^ 21 * (1 + ℓ / s.n) ≤ _
    linarith [mul_le_mul_of_nonneg_left h₃ hk.le]
  have hbp : (0 : ℝ) < s.b := by linarith
  have h₅ := Real.exp_le_exp.mpr h₄
  rw [Real.exp_log (by positivity), le_div_iff₀ (by positivity)] at h₅
  unfold tolerance
  rw [neg_div, Real.exp_neg]
  change 2 ^ 18 * q.B ≤ (s.b : ℝ) * ((Real.exp (2 ^ 21 * intensity q / s.k))⁻¹ / 4)
  field_simp
  linarith

end

end LongTails.Proofs.StrongGrowthTuning
