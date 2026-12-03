import LongTails.Proofs.SeparableLogisticSparseRegime

open LongTails.Algorithms.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticBudget
open LongTails.Proofs.SeparableLogisticSparseRegime

namespace LongTails.Proofs.SeparableLogisticAccuracyRange

lemma margin_window {c n ε : ℝ} (hc : 1 ≤ c) (hn : 1 ≤ n)
    (hjoint : 9*c*Real.log (260*c*Real.log (16*c*max n (1/ε))) ≤ Real.log n) :
    (sparseCount (4*c) n ε : ℝ) ≤ 20*c*n := by
  let L := Real.log (16*c*max n (1/ε))
  let K := ⌊L/Real.log (1+1/(256*c))⌋₊+2
  let H := ⌊8*c⌋₊+1
  have hc' : 0 < c := by linarith
  have hn' : 0 < n := by linarith
  have hL : 1 ≤ L := by
    dsimp only [L]; apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have ha : 1 ≤ max n (1/ε) := hn.trans (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_left ha hc'.le, Real.exp_one_lt_three]
  have hden := Real.log_pos (show 1 < 1+1/(256*c) by linarith [one_div_pos.mpr (show 0<256*c by positivity)])
  have hK : (K : ℝ) ≤ 260*c*L := by
    dsimp only [K]; push_cast
    have hf := Nat.floor_le (div_nonneg (by linarith : 0 ≤ L) hden.le)
    have ha := mul_le_mul_of_nonneg_left (inverse_log hc') (show 0 ≤ L by linarith)
    have hq : L/Real.log (1+1/(256*c)) ≤ L*(1+256*c) := by rw [div_eq_mul_inv]; exact ha
    nlinarith [mul_le_mul_of_nonneg_right hc (by linarith : 0 ≤ L)]
  have hH : (H : ℝ) ≤ 9*c := by dsimp only [H]; push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ 8*c)]
  have hK' : (0:ℝ)<K := by dsimp only [K]; positivity
  have hK₁ : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by dsimp [K]; omega)
  have hpow : (K : ℝ)^H ≤ n := by
    rw [← Real.log_le_log_iff (pow_pos hK' _) hn',Real.log_pow]
    apply (mul_le_mul (hH) (Real.log_le_log hK' hK) (Real.log_nonneg hK₁)
      (by positivity)).trans
    exact hjoint
  rw [sparse_formula]
  change ((⌈16*n*c⌉₊+K^H+1 : ℕ) : ℝ) ≤ _
  push_cast
  have hh := Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*n*c)
  nlinarith [mul_le_mul_of_nonneg_right hc hn'.le]

end LongTails.Proofs.SeparableLogisticAccuracyRange
