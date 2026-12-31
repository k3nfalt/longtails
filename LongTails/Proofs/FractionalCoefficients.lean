import LongTails.Algorithms.FractionalKernel
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Block

noncomputable section

open Finset Matrix

namespace LongTails.Proofs.Fractional

open LongTails.Algorithms.Fractional

@[simp] lemma coeff_zero (p : ℝ) : coeff p 0 = 1 := by simp [coeff]

lemma coeff_step (p : ℝ) (k : ℕ) :
    (k + 1 : ℝ) * coeff p (k + 1) = ((k : ℝ) - p) * coeff p k := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose p (k + 1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul,
    Ring.descPochhammer_eq_factorial_smul_choose, Nat.factorial_succ] at h
  simp [Polynomial.smeval_natCast, nsmul_eq_mul] at h
  unfold coeff
  rw [pow_succ]
  apply mul_left_cancel₀ (show (k.factorial : ℝ) ≠ 0 by positivity)
  linear_combination (-1 : ℝ) ^ k * h

lemma coeff_neg {p : ℝ} (hp : 0 < p) (hp' : p < 1) {k : ℕ} (hk : 0 < k) :
    coeff p k < 0 := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h := coeff_step p k
    rcases k with _ | k
    · simp at h
      linarith
    have ha : p < ((k + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
    exact neg_of_mul_neg_right (h.trans_lt
      (mul_neg_of_pos_of_neg (sub_pos.mpr ha) (ih (Nat.succ_pos k)))) (by positivity)

lemma coeff_mono {p : ℝ} (hp : 0 < p) (hp' : p < 1) {i j : ℕ} (hi : 0 < i)
    (hij : i ≤ j) : coeff p i ≤ coeff p j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih =>
    refine ih.trans ((mul_le_mul_iff_right₀ (show (0 : ℝ) < j + 1 by positivity)).mp ?_)
    rw [coeff_step]
    exact mul_le_mul_of_nonpos_right (by linarith) (coeff_neg hp hp' (hi.trans_le hj)).le

def mass (p : ℝ) (k : ℕ) := ∑ j ∈ range (k + 1), coeff p j

@[simp] lemma mass_zero (p : ℝ) : mass p 0 = 1 := by simp [mass]

lemma mass_link (p : ℝ) (k : ℕ) : (k + 1 : ℝ) * coeff p (k + 1) = -p * mass p k := by
  induction k with
  | zero => simpa using coeff_step p 0
  | succ k ih =>
    rw [coeff_step, show mass p (k + 1) = mass p k + coeff p (k + 1) by
      unfold mass; rw [sum_range_succ _ (k + 1)]]
    push_cast
    linear_combination ih

lemma mass_step (p : ℝ) (k : ℕ) :
    ((k : ℝ) + 1) * mass p (k + 1) = ((k : ℝ) + 1 - p) * mass p k := by
  rw [show mass p (k + 1) = mass p k + coeff p (k + 1) by
    unfold mass; rw [sum_range_succ _ (k + 1)]]
  linear_combination mass_link p k

lemma mass_pos {p : ℝ} (hp' : p < 1) (k : ℕ) : 0 < mass p k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply pos_of_mul_pos_right _ (show (0 : ℝ) ≤ k + 1 by positivity)
    rw [mass_step]
    exact mul_pos (by linarith [Nat.cast_nonneg (α := ℝ) k]) ih

lemma mass_decay {p : ℝ} (hp : 0 < p) (hp' : p < 1) (k : ℕ) :
    mass p (k + 1) * ((k : ℝ) + 2) ^ p ≤ mass p k * ((k : ℝ) + 1) ^ p := by
  let t := (k : ℝ) + 1
  have ht : 0 < t := by unfold t; positivity
  have hs : mass p (k + 1) = (1 - p / t) * mass p k := by
    apply mul_left_cancel₀ ht.ne'
    rw [show t * ((1 - p / t) * mass p k) = (t - p) * mass p k by field_simp]
    exact mass_step p k
  have hh := rpow_one_add_le_one_add_mul_self
    (show -1 ≤ 1 / t by linarith [one_div_pos.mpr ht]) hp.le hp'.le
  rw [show (k : ℝ) + 2 = (1 + 1 / t) * t by unfold t at *; field_simp; ring,
    Real.mul_rpow (by positivity) ht.le, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg ht.le p)
  refine (mul_le_mul_of_nonneg_left hh (mass_pos hp' _).le).trans ?_
  rw [hs, show p * (1 / t) = p / t by ring]
  nlinarith [mul_nonneg (sq_nonneg (p / t)) (mass_pos hp' k).le]

lemma mass_bound {p : ℝ} (hp : 0 < p) (hp' : p < 1) (k : ℕ) :
    mass p (k + 1) * ((k : ℝ) + 2) ^ p ≤ 2 * (1 - p) := by
  induction k with
  | zero =>
    have h := mass_step p 0
    simp at h
    simp only [Nat.cast_zero, zero_add]
    rw [h, mul_comm]
    exact mul_le_mul_of_nonneg_right ((Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1 : ℝ) ≤ 2) hp'.le).trans_eq (Real.rpow_one _)) (by linarith)
  | succ k ih =>
    have h := mass_decay hp hp' (k + 1)
    rw [Nat.cast_succ, show (k : ℝ) + 1 + 1 = k + 2 by ring] at h
    rw [Nat.cast_succ]
    exact h.trans ih

def rampSum (p : ℝ) (k : ℕ) :=
  ∑ j ∈ range (k + 1), coeff p j * ((k : ℝ) + 1 - j)

lemma ramp_identity (p : ℝ) (k : ℕ) :
    (1 - p) * rampSum p k = ((k : ℝ) + 1) * mass p (k + 1) := by
  induction k with
  | zero => simpa [rampSum] using (mass_step p 0).symm
  | succ k ih =>
    have h : rampSum p (k + 1) = rampSum p k + mass p (k + 1) := by
      unfold rampSum mass
      rw [sum_range_succ _ (k + 1), sum_range_succ (coeff p) (k + 1), ← add_assoc,
        ← sum_add_distrib]
      congr 1
      · apply sum_congr rfl
        intro j _
        push_cast
        ring
      · ring
    rw [h, mass_step]
    push_cast
    linear_combination ih

lemma ramp_bounds {p : ℝ} (hp : 0 < p) (hp' : p < 1) (k : ℕ) :
    0 ≤ rampSum p k ∧ rampSum p k * ((k : ℝ) + 1) ^ p ≤ 2 * (k + 1 : ℝ) := by
  have h := sub_pos.mpr hp'
  constructor
  · apply (mul_nonneg_iff_of_pos_left h).mp
    rw [ramp_identity]
    exact mul_nonneg (by positivity) (mass_pos hp' _).le
  apply (mul_le_mul_iff_right₀ h).mp
  rw [← mul_assoc, ramp_identity, mul_assoc]
  have hb := (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity : 0 ≤ (k : ℝ) + 1)
      (by linarith : (k : ℝ) + 1 ≤ k + 2) hp.le) (mass_pos hp' (k+1)).le).trans
        (mass_bound hp hp' k)
  convert mul_le_mul_of_nonneg_left hb (show 0 ≤ (k : ℝ) + 1 by positivity) using 1
  ring

end LongTails.Proofs.Fractional
