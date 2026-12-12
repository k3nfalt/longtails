import LongTails.Algorithms.ConfidenceStationarity
import LongTails.Proofs.HighProbabilityConstants

namespace LongTails.Proofs.StationarityTailGain

open LongTails.Algorithms.HighProbabilityStationarity LongTails.Setups.HighProbabilityStationarity
open LongTails.Algorithms.ConfidenceStationarity LongTails.Proofs.HighProbabilityConstants

noncomputable def shift (q : Params) : ℕ :=
  if q.σ = 0 then ⌈gradientScale q / q.ε⌉₊ else ⌊Real.log (radius q / (2 ^ 20 * q.σ))⌋₊

noncomputable def proxy (q : Params) : ℝ := radius q / (2 ^ 20 * 2 ^ shift q)

noncomputable def exponent (q : Params) (j : ℕ) := pilot q * (j + shift q + 15) / 2

variable {q : Params}
variable (hv : 0 < q.L ∧ 0 ≤ q.σ ∧ 0 ≤ q.Δ ∧ 0 < q.ε ∧ 0 < q.δ ∧ q.δ ≤ 1 / 4)
include hv

lemma gain_nonneg : 0 ≤ gain q := by
  have h := grad_pos hv
  have hσ := hv.2.1
  exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))

lemma proxy_pos : 0 < proxy q := by
  have h := radius_pos hv
  unfold proxy
  positivity

lemma proxy_ge : q.σ ≤ proxy q := by
  rcases hv.2.1.eq_or_lt with hz|hs
  · exact hz.symm.le.trans (proxy_pos hv).le
  have hb := radius_pos hv
  have hr : 1 ≤ radius q / (2 ^ 20 * q.σ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith [radius_ge hv, sigma_le_noise hv]
  have he : (shift q : ℝ) ≤ Real.log (radius q / (2 ^ 20 * q.σ)) := by
    rw [shift, ite_eq_right hs.ne']
    exact Nat.floor_le (Real.log_nonneg hr)
  have hp : (2 : ℝ) ^ shift q ≤ radius q / (2 ^ 20 * q.σ) := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans he
  unfold proxy
  rw [le_div_iff₀ (by positivity)]
  rw [le_div_iff₀ (by positivity)] at hp
  linarith

lemma gain_le (hs : 0 < q.σ) : gain q ≤ scales q + (shift q : ℝ) + 24 := by
  have hB := radius_pos hv
  have hG := grad_pos hv
  have hR := radius_ge hv
  have hpow : (1 : ℝ) ≤ 2 ^ scales q := one_le_pow₀ (by norm_num)
  have hm : 1 + gradientScale q / q.σ ≤ 4 * 2 ^ scales q * radius q / q.σ := by
    rw [← mul_div_cancel_right₀ (1 : ℝ) hs.ne', ← add_div, div_le_div_iff_of_pos_right hs]
    nlinarith [sigma_le_noise hv, scales_cover hv, mul_le_mul_of_nonneg_right hpow hB.le]
  have hf : Real.log (radius q / (2 ^ 20 * q.σ)) < (shift q : ℝ) + 1 := by
    rw [shift, ite_eq_right hs.ne']
    exact Nat.lt_floor_add_one _
  apply (Real.log_le_log (by positivity) hm).trans
  rw [show 4 * 2 ^ scales q * radius q / q.σ =
    2 ^ (scales q + 22) * (radius q / (2 ^ 20 * q.σ)) by rw [pow_add]; ring,
    Real.log_mul (by positivity) (by positivity), Real.log_pow]
  push_cast
  nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (scales q)]

omit hv in
lemma pilot_lower : 2 ^ 32 * (noiseScale q ^ 2 / q.ε ^ 2 +
    gradientScale q / gain q * (confidence q + 4) / (steps q * q.ε)) ≤ (pilot q : ℝ) :=
  Nat.le_ceil _

lemma pilot_noise : 2 ^ 32 * (noiseScale q ^ 2 / q.ε ^ 2) ≤ (pilot q : ℝ) := by
  have h := gain_nonneg hv
  have hg := grad_pos hv
  have he := hv.2.2.2.1
  have hl : 0 < confidence q := by linarith [confidence_ge hv]
  exact le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity))
    (by positivity)) (pilot_lower (q := q))

lemma pilot_nat : 2 ^ 32 ≤ pilot q := by
  exact_mod_cast (show (2 : ℝ) ^ 32 ≤ pilot q by linarith [pilot_noise hv, noise_ratio_ge hv])

lemma exponent_ge (j : ℕ) : pilot q + 2 * j + 14 ≤ exponent q j := by
  have h := pilot_nat hv
  unfold exponent
  rw [Nat.le_div_iff_mul_le (by norm_num)]
  nlinarith

lemma exponent_real (j : ℕ) :
    (pilot q : ℝ) * (j + (shift q : ℝ) + 14) ≤ 2 * exponent q j := by
  have h := pilot_nat hv
  have he : pilot q * (j + shift q + 14) ≤ 2 * exponent q j := by
    unfold exponent
    have := Nat.lt_div_mul_add (a := pilot q * (j + shift q + 15)) (b := 2) (by norm_num)
    nlinarith
  exact_mod_cast he

lemma scale_chance (j : ℕ) :
    (10 * proxy q / (2 ^ j * radius q / 2)) ^ pilot q ≤
      (1 / 2 : ℝ) ^ (2 * exponent q j) := by
  have hB := radius_pos hv
  have hs := proxy_pos hv
  have hbase : 10 * proxy q / (2 ^ j * radius q / 2) ≤ (1 / 2 : ℝ) ^ (j + shift q + 15) := by
    rw [one_div_pow, pow_add, pow_add]
    unfold proxy
    field_simp
    norm_num
  refine (pow_le_pow_left₀ (by positivity) hbase (pilot q)).trans ?_
  rw [← pow_mul, mul_comm]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.mul_div_le _ _)

lemma pilot_mass_gain (j : ℕ) :
    2 ^ 27 * (confidence q + j + 1) * (radius q + gradientScale q) ≤
      pilot q * (steps q : ℝ) * q.ε * (scales q + (shift q : ℝ) + j + 24) := by
  have ht := steps_pos (q := q)
  have he := hv.2.2.2.1
  have hl := confidence_ge hv
  have hg := grad_pos hv
  have hb := radius_pos hv
  have hγ := gain_nonneg hv
  have hS := noise_pos hv
  let X := (pilot q : ℝ) * steps q * q.ε
  let Y := (scales q : ℝ) + shift q + j + 24
  have hy : (j : ℝ) + 1 ≤ Y := by
    unfold Y
    linarith [Nat.cast_nonneg (α := ℝ) (scales q), Nat.cast_nonneg (α := ℝ) (shift q)]
  have hj : 0 ≤ (j : ℝ) := by positivity
  have hx : 0 ≤ X := by unfold X; positivity
  have hx1 : 2 ^ 32 * (steps q * noiseScale q ^ 2 / q.ε) ≤ X := by
    have h := mul_le_mul_of_nonneg_right (pilot_noise hv) (show 0 ≤ (steps q : ℝ) * q.ε by positivity)
    unfold X
    convert h using 1 <;> field_simp
  have hA : 0 ≤ q.L * q.Δ / q.ε ^ 2 := div_nonneg (mul_nonneg hv.1.le hv.2.2.1) (sq_nonneg _)
  have hx2 : 2 ^ 32 * ((confidence q + 1) * radius q) ≤ X := by
    refine le_trans ?_ hx1
    have ht' : 2 ^ 20 * (confidence q + 1) ≤ (steps q : ℝ) := by linarith [steps_ge hv]
    unfold radius
    field_simp
    nlinarith
  have hx3 : 2 ^ 32 * ((confidence q + 1) * q.ε) ≤ X := by
    have hbe : q.ε ≤ radius q := by linarith [eps_le_noise hv, radius_ge hv]
    nlinarith [mul_le_mul_of_nonneg_left hbe (show 0 ≤ confidence q + 1 by linarith)]
  have hx4 : 2 ^ 32 * gradientScale q ≤ X := by
    have ht' : q.L * q.Δ / q.ε ^ 2 + 1 ≤ (steps q : ℝ) := by linarith [steps_ge hv]
    have h0 := Real.sq_sqrt (mul_nonneg hv.1.le hv.2.2.1)
    have ht'' : gradientScale q ≤ (steps q : ℝ) * q.ε := by
      have ht2 : q.L * q.Δ / q.ε ^ 2 + 2 ≤ (steps q : ℝ) := by linarith [steps_ge hv]
      rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)] at ht2
      apply le_of_mul_le_mul_right _ he
      unfold gradientScale
      nlinarith [sq_nonneg (Real.sqrt (q.L * q.Δ) - q.ε)]
    have hm : (2 : ℝ) ^ 32 ≤ pilot q := by exact_mod_cast pilot_nat hv
    unfold X
    nlinarith [mul_le_mul_of_nonneg_right hm (show 0 ≤ (steps q : ℝ) * q.ε by positivity)]
  have hx5 : 2 ^ 32 * (confidence q + 1) * gradientScale q ≤ X * Y := by
    rcases hv.2.1.eq_or_lt with hz|hs
    · have hy' : gradientScale q / q.ε ≤ Y := by
        have h : gradientScale q / q.ε ≤ (shift q : ℝ) := by
          rw [shift, ite_eq_left hz.symm]
          exact Nat.le_ceil _
        unfold Y
        linarith [Nat.cast_nonneg (α := ℝ) (scales q)]
      rw [div_le_iff₀ he] at hy'
      have hy0 : 0 ≤ Y := by linarith
      nlinarith [mul_le_mul_of_nonneg_right hx3 hy0,
        mul_le_mul_of_nonneg_left hy' (show 0 ≤ confidence q + 1 by linarith)]
    · have hγp : 0 < gain q := Real.log_pos (lt_add_of_pos_right _ (by positivity))
      have hγY : gain q ≤ Y := by unfold Y; linarith [gain_le hv hs]
      have hm : 2 ^ 32 * (gradientScale q / gain q * (confidence q + 4) /
          (steps q * q.ε)) ≤ (pilot q : ℝ) := by
        linarith [pilot_lower (q := q), noise_ratio_ge hv]
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at hm
      have hmul := mul_le_mul_of_nonneg_right hm hγp.le
      have hid : 2 ^ 32 * (gradientScale q / gain q * (confidence q + 4)) * gain q =
          2 ^ 32 * gradientScale q * (confidence q + 4) := by field_simp
      rw [hid] at hmul
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hγY hx)
      unfold X
      linarith
  have h1 : 0 ≤ confidence q + 1 := by linarith
  have h2 : 2 ^ 32 * (confidence q + j + 1) * radius q ≤ X * Y := by
    have h3 : confidence q + j + 1 ≤ (confidence q + 1) * Y := by
      nlinarith [mul_le_mul_of_nonneg_left hy h1]
    nlinarith [mul_le_mul_of_nonneg_right h3 hb.le,
      mul_le_mul_of_nonneg_right hx2 (show 0 ≤ Y by linarith)]
  have h4 : 2 ^ 32 * (j : ℝ) * gradientScale q ≤ X * Y := by
    nlinarith [mul_le_mul_of_nonneg_right hx4 hj, mul_le_mul_of_nonneg_left hy hx]
  change _ ≤ X * Y
  linarith [mul_nonneg hx (show 0 ≤ Y by linarith)]

end LongTails.Proofs.StationarityTailGain
