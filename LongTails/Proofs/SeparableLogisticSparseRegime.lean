import LongTails.Proofs.SeparableLogisticBudget
import Mathlib.Analysis.Complex.ExponentialBounds

open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticBudget

namespace LongTails.Proofs.SeparableLogisticSparseRegime

lemma inverse_log {c : ℝ} (hc : 0 < c) :
    (Real.log (1+1/(256*c)))⁻¹ ≤ 1+256*c := by
  let b := 256*c
  have hb : 0 < b := by dsimp [b]; positivity
  have hL : 0 < Real.log (1+1/b) := Real.log_pos (by linarith [one_div_pos.mpr hb])
  have h := Real.log_le_sub_one_of_pos (show 0 < (1+1/b)⁻¹ by positivity)
  rw [Real.log_inv] at h
  have heq : (1+1/b)⁻¹ = b/(b+1) := by field_simp
  rw [heq] at h
  have he' : 1-b/(b+1)=1/(b+1) := by field_simp; ring
  have hlow : 1/(b+1) ≤ Real.log (1+1/b) := he' ▸ (by linarith)
  change (Real.log (1+1/b))⁻¹ ≤ 1+b
  rw [← one_div,div_le_iff₀ hL]
  have hh := (div_le_iff₀ (by positivity : 0 < b+1)).mp hlow
  linarith

lemma high_accuracy {c n ε : ℝ} (hc : 1 ≤ c) (hn : 4096 ≤ Real.log n) (hnp : 0 < n)
    (hlog : Real.log (1/ε) ≤ (Real.log n)^2)
    (hjoint : 64*c*Real.log (Real.log n) ≤ Real.log n) :
    (sparseCount (4*c) n ε : ℝ) ≤ 20*c*n := by
  let A := Real.log n
  let L := Real.log (16*c*max n (1/ε))
  let K := ⌊L/Real.log (1+1/(256*c))⌋₊+2
  let H := ⌊8*c⌋₊+1
  have hc' : 0 < c := by linarith
  have hA : 4096 ≤ A := hn
  have hAp : 0 < A := by linarith
  have hln : 1 ≤ Real.log A := (Real.le_log_iff_exp_le hAp).mpr (by linarith [Real.exp_one_lt_three])
  have hca : c ≤ A := by
    change 64*c*Real.log A ≤ A at hjoint
    nlinarith [mul_le_mul_of_nonneg_left hln hc'.le]
  have hAn : A ≤ n := by dsimp only [A]; linarith [Real.log_le_sub_one_of_pos hnp]
  have hmn : 0 < max n (1/ε) := hnp.trans_le (le_max_left _ _)
  have hL0 : 0 ≤ L := Real.log_nonneg (by
    have hbig : 1 ≤ max n (1/ε) := (by linarith : 1 ≤ n).trans (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left hbig hc'.le])
  have hsum : Real.log (max n (1/ε)) ≤ A^2 := by
    by_cases h : n ≤ 1/ε
    · rw [max_eq_right h]; exact hlog
    · rw [max_eq_left (le_of_not_ge h)]
      change A ≤ A^2
      nlinarith [sq_nonneg (A-1)]
  have hL : L ≤ 3*A^2 := by
    dsimp only [L]; rw [Real.log_mul (by positivity) hmn.ne',Real.log_mul (by norm_num) hc'.ne']
    have h := Real.log_le_sub_one_of_pos hc'
    nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16),sq_nonneg (A-1)]
  have hden := Real.log_pos (show 1 < 1+1/(256*c) by linarith [one_div_pos.mpr (show 0<256*c by positivity)])
  have hk : (K : ℝ) ≤ A^4 := by
    dsimp only [K]; push_cast
    have hh := Nat.floor_le (div_nonneg hL0 hden.le)
    have hq : L/Real.log (1+1/(256*c)) ≤ (3*A^2)*(1+256*c) := by
      rw [div_eq_mul_inv]; exact mul_le_mul hL (inverse_log hc') (inv_pos.mpr hden).le (by positivity)
    have h₁ := mul_le_mul_of_nonneg_left hca (sq_nonneg A)
    have h₂ := mul_le_mul_of_nonneg_left hA (show 0 ≤ A^3 by positivity)
    have h₃ : A^2 ≤ A^3 := by nlinarith [mul_le_mul_of_nonneg_right (by linarith : 1 ≤ A) (sq_nonneg A)]
    nlinarith only [hh,hq,h₁,h₂,h₃,show 1 ≤ A^2 by nlinarith [sq_nonneg (A-1)]]
  have hH : (H : ℝ) ≤ 9*c := by
    dsimp only [H]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ 8*c)]
  have hk' : 0 < (K : ℝ) := by dsimp [K]; positivity
  have hpow : (K : ℝ)^H ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos hk' _) hnp,Real.log_pow]
    have hh := Real.log_le_log hk' hk
    rw [Real.log_pow] at hh
    push_cast at hh
    change _ ≤ A
    change 64*c*Real.log A ≤ A at hjoint
    nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg H : 0 ≤ (H : ℝ)),
      mul_le_mul_of_nonneg_right hH (by linarith : 0 ≤ Real.log A),mul_nonneg hc'.le (by linarith : 0 ≤ Real.log A)]
  rw [sparse_formula]; change ((⌈16*n*c⌉₊+K^H+1 : ℕ) : ℝ) ≤ _
  push_cast
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*n*c)
  nlinarith [mul_le_mul_of_nonneg_right hc hnp.le]

end LongTails.Proofs.SeparableLogisticSparseRegime
