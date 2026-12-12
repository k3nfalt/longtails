import LongTails.Proofs.SparseEnvelopeTrajectory

namespace LongTails.Proofs.SparseEnvelope

lemma warm_length {k : ℝ} (hk : 16 ≤ k) :
    2 * (k ^ 2 / 256 + 2) * (1 - k⁻¹ / 4) ^ ⌈16 * k * Real.log k⌉₊ ≤ k⁻¹ / 32 := by
  let B := ⌈16 * k * Real.log k⌉₊
  have hk0 : 0 < k := by linarith
  have ht : k⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have h1 : 1 - k⁻¹ / 4 ≤ Real.exp (-(k⁻¹ / 4)) := by
    linarith [Real.add_one_le_exp (-(k⁻¹ / 4))]
  have h2 : (B : ℝ) * (-(k⁻¹ / 4)) ≤ -(4 * Real.log k) := by
    have hb : 16 * k * Real.log k ≤ B := Nat.le_ceil _
    field_simp
    linarith
  have h3 : (1 - k⁻¹ / 4) ^ B ≤ (k ^ 4)⁻¹ := by
    refine (pow_le_pow_left₀ (by linarith) h1 B).trans ?_
    rw [← Real.exp_nat_mul]
    refine (Real.exp_le_exp.mpr h2).trans_eq ?_
    rw [Real.exp_neg, show 4 * Real.log k = Real.log (k ^ 4) by
      rw [Real.log_pow]; norm_num, Real.exp_log (by positivity)]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2 * (k ^ 2 / 256 + 2))).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hk (sq_nonneg k)]

lemma tune_k {k : ℝ} (hk : 16 ≤ k) :
    Tuning (k ^ 2 / 256) k⁻¹ ⌈16 * k * Real.log k⌉₊ := by
  have hk0 : 0 < k := by linarith
  refine ⟨by nlinarith, by positivity, ?_, ?_, warm_length hk⟩
  · rw [inv_le_comm₀ hk0 (by norm_num)]
    norm_num
    linarith
  · field_simp
    norm_num

lemma depth_choice {T a : ℝ} (hT : 1 < T) (ha : 0 < a) (ha1 : a < 1) :
    let d := ⌈Real.log T / (-2 * Real.log a)⌉₊
    let k := 16 * T ^ (1 / (2 * (d : ℝ)))
    16 ≤ k ∧ a * k ≤ 16 ∧ (k ^ 2 / 256) ^ d = T := by
  let d := ⌈Real.log T / (-2 * Real.log a)⌉₊
  have hT0 : 0 < T := by linarith
  have hl := Real.log_pos hT
  have hla := Real.log_neg ha ha1
  have hden : 0 < -2 * Real.log a := by linarith
  have hd : Real.log T / (-2 * Real.log a) ≤ (d : ℝ) := Nat.le_ceil _
  have hd0 := lt_of_lt_of_le (div_pos hl hden) hd
  rw [div_le_iff₀ hden] at hd
  let s := T ^ (1 / (2 * (d : ℝ)))
  have hs : 1 ≤ s := Real.one_le_rpow hT.le (by positivity)
  have hs0 : 0 < s := by linarith
  have hlog : Real.log s = 1 / (2 * (d : ℝ)) * Real.log T := Real.log_rpow hT0 _
  change 16 ≤ 16 * s ∧ a * (16 * s) ≤ 16 ∧ ((16 * s) ^ 2 / 256) ^ d = T
  refine ⟨by linarith, ?_, ?_⟩
  · have h : a * s ≤ 1 := by
      apply (Real.log_le_log_iff (by positivity) (by norm_num)).mp
      rw [Real.log_mul ha.ne' hs0.ne', hlog, Real.log_one]
      field_simp
      linarith
    linarith
  · rw [show (16 * s) ^ 2 / 256 = s ^ 2 by ring]
    apply Real.log_injOn_pos (show 0 < (s ^ 2) ^ d by positivity) hT0
    rw [Real.log_pow, Real.log_pow, hlog]
    push_cast
    field_simp

end LongTails.Proofs.SparseEnvelope
