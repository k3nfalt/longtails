import LongTails.Proofs.StationarityTailGain

namespace LongTails.Proofs.StationarityScale

open LongTails.Algorithms.HighProbabilityStationarity LongTails.Setups.HighProbabilityStationarity
open LongTails.Algorithms.ConfidenceStationarity LongTails.Proofs.HighProbabilityConstants
open LongTails.Proofs.StationarityTailGain

lemma scale_weight (j J h : ℕ) :
    ((J : ℝ) + h + j + 24) * (1 / 2 : ℝ) ^ J ≤
      4 * (j + (h : ℝ) + 14) * ((1 / 4 : ℝ) ^ j + (1 / 2 : ℝ) ^ J) := by
  have hd : ((J - 2 * j : ℕ) : ℝ) * (1 / 2 : ℝ) ^ J ≤ (1 / 4 : ℝ) ^ j := by
    rcases le_total (2 * j) J with hj|hj
    · have h₁ : ((J - 2 * j : ℕ) : ℝ) ≤ 2 ^ (J - 2 * j) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := J - 2 * j)).le
      refine (mul_le_mul_of_nonneg_right h₁ (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J)).trans ?_
      have he : (1 / 2 : ℝ) ^ J = (1 / 2) ^ (J - 2 * j) * (1 / 4) ^ j := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, ← pow_mul, ← pow_add, Nat.sub_add_cancel hj]
      rw [he, ← mul_assoc, ← mul_pow]
      norm_num
    · rw [Nat.sub_eq_zero_of_le hj, Nat.cast_zero, zero_mul]
      positivity
  have he : (J : ℝ) ≤ ((J - 2 * j : ℕ) : ℝ) + 2 * j := by exact_mod_cast (show J ≤ J - 2 * j + 2 * j by omega)
  have hj : (0 : ℝ) ≤ j := by positivity
  have hh : (0 : ℝ) ≤ h := by positivity
  have ha : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ j := by positivity
  have hb : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ J := by positivity
  nlinarith [mul_le_mul_of_nonneg_right he hb]

variable {q : Params}
variable (hv : 0 < q.L ∧ 0 ≤ q.σ ∧ 0 ≤ q.Δ ∧ 0 < q.ε ∧ 0 < q.δ ∧ q.δ ≤ 1 / 4)
include hv

lemma pilot_rare (j : ℕ) :
    (steps q : ℝ) * (1 / 2 : ℝ) ^ exponent q j ≤ counts q j / 4 := by
  have hb := radius_pos hv
  have he := hv.2.2.2.1
  have hx : 2 ^ 12 * radius q ≤ pilot q * q.ε := by
    have h := pilot_noise hv
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at h
    unfold radius
    rw [← mul_div_assoc, div_le_iff₀ he]
    linarith
  have hn : (2 : ℝ) ^ 14 * 4 ^ j * pilot q ≤ 2 ^ exponent q j := by
    have hp : (pilot q : ℝ) ≤ 2 ^ pilot q := by exact_mod_cast (Nat.lt_two_pow_self (n := pilot q)).le
    refine le_trans (mul_le_mul_of_nonneg_left hp (by positivity : (0 : ℝ) ≤ 2 ^ 14 * 4 ^ j)) ?_
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_add, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by have := exponent_ge hv j; omega)
  have hsmall : (1 / 2 : ℝ) ^ exponent q j ≤
      q.ε / (2 ^ 16 * radius q) * (1 / 4 : ℝ) ^ j / 4 := by
    rw [one_div_pow, one_div_pow]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hn he.le,
      mul_le_mul_of_nonneg_left hx (show (0 : ℝ) ≤ 4 ^ j by positivity),
      mul_pos (show (0 : ℝ) < 4 ^ j by positivity) hb]
  refine (mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (steps q))).trans ?_
  unfold counts
  rw [mul_div_assoc (steps q : ℝ) q.ε, mul_assoc, mul_div_assoc (steps q : ℝ)]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

lemma pilot_exponent (j : ℕ) :
    4 * (confidence q + j + 1) ≤ exponent q j * counts q j := by
  let u := confidence q + j + 1
  let a := (1 / 4 : ℝ) ^ j + (1 / 2 : ℝ) ^ scales q
  have he := hv.2.2.2.1
  have hb := radius_pos hv
  have ht := steps_pos (q := q)
  have hu : 0 < u := by unfold u; linarith [confidence_ge hv, Nat.cast_nonneg (α := ℝ) j]
  have hcap : 2 ^ scales q * radius q ≤ 6 * (radius q + gradientScale q) := by
    linarith [scales_le_cap hv]
  have h1 : 2 ^ 27 * u * (2 ^ scales q * radius q) ≤
      6 * pilot q * (steps q : ℝ) * q.ε * (scales q + (shift q : ℝ) + j + 24) := by
    have hh := pilot_mass_gain hv j
    unfold u
    unfold u at hu
    nlinarith [mul_le_mul_of_nonneg_left hcap hu.le]
  have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ scales q by positivity)
  rw [mul_assoc (2 ^ 27 * u), mul_right_comm ((2 : ℝ) ^ scales q), ← mul_pow,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_pow, one_mul] at h2
  have h3 := mul_le_mul_of_nonneg_left (scale_weight j (scales q) (shift q))
    (show (0 : ℝ) ≤ 6 * pilot q * (steps q : ℝ) * q.ε by positivity)
  have h4 := mul_le_mul_of_nonneg_right (exponent_real hv j)
    (show (0 : ℝ) ≤ (steps q : ℝ) * q.ε * a by unfold a; positivity)
  change 4 * u ≤ exponent q j * ((steps q : ℝ) * q.ε / (2 ^ 16 * radius q) * a)
  field_simp
  unfold a at *
  linarith [mul_pos hu hb]

lemma scale_decay (j : ℕ) :
    (steps q : ℝ) * (1 / 2 : ℝ) ^ exponent q j - exponent q j * Real.log 2 * counts q j ≤
      -(confidence q + j + 1) := by
  have hb := radius_pos hv
  have he := hv.2.2.2.1
  have hc : 0 ≤ counts q j := by unfold counts; positivity
  have hn : 1 ≤ (exponent q j : ℝ) := by
    exact_mod_cast (show 1 ≤ exponent q j by have := exponent_ge hv j; omega)
  have hl : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith [pilot_exponent hv j, pilot_rare hv j, mul_le_mul_of_nonneg_right hn hc,
    mul_le_mul_of_nonneg_right hl (show 0 ≤ (exponent q j : ℝ) * counts q j by positivity)]
lemma scale_total :
    ∑ j ∈ Finset.range (scales q + 1), Real.exp ((steps q : ℝ) * (1 / 2 : ℝ) ^ exponent q j -
      exponent q j * Real.log 2 * counts q j) ≤ Real.exp (-confidence q) := by
  have he1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp (1 : ℝ)
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith
  calc ∑ j ∈ Finset.range (scales q + 1), Real.exp ((steps q : ℝ) * (1 / 2 : ℝ) ^ exponent q j -
        exponent q j * Real.log 2 * counts q j) ≤
      ∑ j ∈ Finset.range (scales q + 1), Real.exp (-confidence q) * (1 / 2) * (1 / 2 : ℝ) ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine (Real.exp_le_exp.mpr (scale_decay hv j)).trans ?_
        have : Real.exp (-(confidence q + j + 1)) =
            Real.exp (-confidence q) * Real.exp (-1) * Real.exp (-1) ^ j := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]; ring_nf
        rw [this]
        have h0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
        gcongr
    _ = Real.exp (-confidence q) * (1 / 2) * ∑ j ∈ Finset.range (scales q + 1), (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (-confidence q) * (1 / 2) * 2 :=
        mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = Real.exp (-confidence q) := by ring

end LongTails.Proofs.StationarityScale
