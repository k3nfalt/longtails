import LongTails.Proofs.StationarityTailGain

namespace LongTails.Proofs.StationarityBudget

open LongTails.Algorithms.HighProbabilityStationarity LongTails.Setups.HighProbabilityStationarity
open LongTails.Algorithms.ConfidenceStationarity LongTails.Proofs.HighProbabilityConstants
open LongTails.Proofs.StationarityTailGain

lemma plan_cost {q : Params} (hv : spec.valid q) :
    (8 * blockSize q * 2 ^ rounds q) * (rounds q + 1) + (pilot q + clipSize q) * steps q ≤
      ⌈2 ^ 73 * ((1 + q.σ ^ 2 / q.ε ^ 2) * (q.L * q.Δ / q.ε ^ 2 +
        confidence q * Real.log (2 + confidence q) ^ 3) +
        gradientScale q / gain q * confidence q / q.ε)⌉₊ := by
  have hl := confidence_ge hv
  have hl0 : 0 < confidence q := by linarith
  have he := hv.2.2.2.1
  have hσ := hv.2.1
  have hL := hv.1
  have hΔ := hv.2.2.1
  have hA0 : 0 ≤ q.L * q.Δ / q.ε ^ 2 := div_nonneg (mul_nonneg hL.le hΔ) (sq_nonneg _)
  have hσ0 : 0 ≤ q.σ ^ 2 / q.ε ^ 2 := by positivity
  have hS2 : noiseScale q ^ 2 / q.ε ^ 2 ≤ 2 * (1 + q.σ ^ 2 / q.ε ^ 2) := by
    have h1 : noiseScale q ^ 2 ≤ 2 * (q.ε ^ 2 + q.σ ^ 2) := by
      unfold noiseScale; nlinarith [sq_nonneg (q.σ - q.ε)]
    calc noiseScale q ^ 2 / q.ε ^ 2 ≤ 2 * (q.ε ^ 2 + q.σ ^ 2) / q.ε ^ 2 :=
          div_le_div_of_nonneg_right h1 (by positivity)
      _ = 2 * (1 + q.σ ^ 2 / q.ε ^ 2) := by field_simp
  have hT := steps_le hv
  have hTpos := steps_pos (q := q)
  have hT2 : (steps q : ℝ) ≤ 2 ^ 21 * (q.L * q.Δ / q.ε ^ 2 + confidence q) := by linarith
  have hmc : (clipSize q : ℝ) ≤ 2 ^ 42 * (1 + q.σ ^ 2 / q.ε ^ 2) := by
    have h1 := clip_le hv
    have h2 : 2 ^ 41 * noiseScale q ^ 2 / q.ε ^ 2 = 2 ^ 41 * (noiseScale q ^ 2 / q.ε ^ 2) := by ring
    rw [h2] at h1
    linarith
  let r := gradientScale q / gain q
  have hr : 0 ≤ r := div_nonneg (grad_pos hv).le (gain_nonneg hv)
  have hX : 0 ≤ r * (confidence q + 4) / (steps q * q.ε) := by positivity
  have hp : (pilot q : ℝ) ≤ 2 ^ 34 * (1 + q.σ ^ 2 / q.ε ^ 2) +
      2 ^ 32 * (r * (confidence q + 4) / (steps q * q.ε)) := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 2 ^ 32 * (noiseScale q ^ 2 / q.ε ^ 2 +
      r * (confidence q + 4) / (steps q * q.ε)) by positivity)
    change (pilot q : ℝ) < _ at h
    linarith
  have hphase1 : ((pilot q : ℝ) + clipSize q) * steps q ≤
      2 ^ 65 * ((q.L * q.Δ / q.ε ^ 2 + confidence q) * (1 + q.σ ^ 2 / q.ε ^ 2)) +
        2 ^ 33 * (r * confidence q / q.ε) := by
    have hsum : (pilot q : ℝ) + clipSize q ≤ 2 ^ 43 * (1 + q.σ ^ 2 / q.ε ^ 2) +
        2 ^ 32 * (r * (confidence q + 4) / (steps q * q.ε)) := by linarith
    have h1 := mul_le_mul_of_nonneg_right hsum hTpos.le
    rw [add_mul, add_mul, mul_assoc (2 ^ 32 : ℝ),
      show r * (confidence q + 4) / (steps q * q.ε) * (steps q : ℝ) =
        r * (confidence q + 4) / q.ε by field_simp] at h1
    have h2 := mul_le_mul_of_nonneg_left hT2 (show 0 ≤ 1 + q.σ ^ 2 / q.ε ^ 2 by positivity)
    have h3 : r * (confidence q + 4) / q.ε ≤ 2 * (r * confidence q / q.ε) := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith) he.le
    linarith [mul_nonneg (add_nonneg hA0 hl0.le) hσ0]
  have hlg : 1 ≤ Real.log (2 + confidence q) := by
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_d9]
  let S := (1 + q.σ ^ 2 / q.ε ^ 2) * (confidence q * Real.log (2 + confidence q) ^ 3)
  have hS : (1 + q.σ ^ 2 / q.ε ^ 2) * confidence q ≤ S := by
    unfold S
    rw [← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hlg)
  have hsel : (((8 * blockSize q * 2 ^ rounds q) * (rounds q + 1) : ℕ) : ℝ) ≤
      2 ^ 71 * S + 1 := by
    let z : Params := {q with Δ := 0}
    have hz : spec.valid z := ⟨hL, hσ, le_rfl, he, hv.2.2.2.2⟩
    have h := plan_le_budget (q := z) hz
    simp only [z, mul_zero, zero_div, zero_add, Real.sqrt_zero, zero_mul, add_zero] at h
    have hh : (8 * blockSize q * 2 ^ rounds q) * (rounds q + 1) ≤ ⌈2 ^ 71 * S⌉₊ :=
      (Nat.le_add_right _ _).trans h
    refine le_trans (Nat.cast_le.mpr hh) (Nat.ceil_lt_add_one ?_).le
    exact mul_nonneg (by positivity) (le_trans (by positivity) hS)
  have hreal : (((8 * blockSize q * 2 ^ rounds q) * (rounds q + 1) +
      (pilot q + clipSize q) * steps q : ℕ) : ℝ) ≤
      2 ^ 73 * ((1 + q.σ ^ 2 / q.ε ^ 2) * (q.L * q.Δ / q.ε ^ 2 +
        confidence q * Real.log (2 + confidence q) ^ 3) + r * confidence q / q.ε) := by
    push_cast at hsel ⊢
    unfold S at hsel hS
    linarith [mul_nonneg hA0 hσ0, mul_nonneg hσ0 hl0.le, show 0 ≤ r * confidence q / q.ε by positivity]
  exact_mod_cast hreal.trans (Nat.le_ceil _)

end LongTails.Proofs.StationarityBudget
