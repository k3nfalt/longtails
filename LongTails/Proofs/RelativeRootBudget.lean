import LongTails.Proofs.MintyChainLowerBound

namespace LongTails.Proofs.RelativeRootBudget

lemma bounds (M : ℝ) (hm : 4096 ≤ M) (d k : ℕ) (hd : 32768 * M ^ 2 ≤ d)
    (hk : k ≤ ⌊min (Real.sqrt (d / (8192 * M ^ 2))) (((d : ℝ) / 524288) ^ (1 / 3 : ℝ))⌋₊ - 2) :
    ∃ δ D : ℝ, 0 < δ ∧ δ ≤ 1/M ∧ (k+1 : ℝ) * δ^2 ≤ 1/64 ∧ 0 < D ∧
      D + (k+2 : ℕ) ≤ d ∧ 4 * ((k+2 : ℕ) ^ 2 * (32^2 / δ^2)) ≤ D := by
  have hp : 0 < M := by linarith
  let K : ℝ := k + 2
  have hK : 1 ≤ K := by unfold K; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hKp : 0 < K := by linarith
  have hm2 : 1 ≤ M ^ 2 := by nlinarith
  let m := min (Real.sqrt (d / (8192 * M ^ 2))) (((d : ℝ) / 524288) ^ (1 / 3 : ℝ))
  have hbound : K^2 * (8192*M^2) ≤ d ∧ K^3 * 524288 ≤ d := by
    by_cases h : k + 2 ≤ ⌊m⌋₊
    · have he : ((k+2 : ℕ) : ℝ) ≤ m := (Nat.le_floor_iff (by unfold m; positivity)).mp h
      push_cast at he
      have hs := pow_le_pow_left₀ hKp.le (he.trans (min_le_left ..)) 2
      have hc := pow_le_pow_left₀ hKp.le (he.trans (min_le_right ..)) 3
      rw [Real.sq_sqrt (by positivity), le_div_iff₀ (by positivity)] at hs
      rw [MintyChainLowerBound.rpow_cube _ (by positivity), le_div_iff₀ (by positivity)] at hc
      exact ⟨hs, hc⟩
    · change k ≤ ⌊m⌋₊ - 2 at hk
      have hz : k = 0 := by omega
      have h2 : K = 2 := by simp [K, hz]
      rw [h2]
      constructor <;> linarith [show 128 ≤ M^2 by nlinarith]
  let H := max (M^2) (64 * K)
  have hH : M^2 ≤ H := le_max_left ..
  have hH' : 64*K ≤ H := le_max_right ..
  have hpos : 0 < H := by linarith
  have hdpos : 0 < (d : ℝ) := by linarith
  have hδ : (1 / Real.sqrt H)^2 = 1/H := by rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
  refine ⟨1 / Real.sqrt H, d / 2, by positivity, ?_, ?_, by positivity, ?_, ?_⟩
  · exact one_div_le_one_div_of_le hp (Real.le_sqrt_of_sq_le hH)
  · rw [hδ, ← mul_div_assoc, div_le_iff₀ hpos]
    unfold K at hH'
    linarith
  · push_cast
    change (d : ℝ)/2 + K ≤ d
    nlinarith [hbound.1, mul_le_mul_of_nonneg_left hm2 (sq_nonneg K)]
  · rw [hδ, one_div, div_inv_eq_mul]
    push_cast
    change 4 * (K^2 * (32^2 * H)) ≤ (d : ℝ)/2
    unfold H
    rcases le_total (M^2) (64*K) with h|h
    · rw [max_eq_right h]
      linarith [hbound.2]
    · rw [max_eq_left h]
      linarith [hbound.1]

end LongTails.Proofs.RelativeRootBudget
