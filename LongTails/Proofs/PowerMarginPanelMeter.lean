import LongTails.Proofs.PowerMarginPanelScale

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Meter

variable {L δ : ℝ}

lemma tiny_sig (hL : 2^20 ≤ L) : exp (-L) ≤ (2^150*L^20)⁻¹ := by
  have h₁ : 0 < L := by linarith
  rw [exp_neg]
  apply (inv_le_inv₀ (exp_pos _) (by positivity)).mpr
  have ht : 256*L ≤ exp (L/20) := by
    rw [show L/20 = L/40+L/40 by ring,exp_add,←sq]
    have hu := add_one_le_exp (L/40)
    nlinarith [mul_le_mul_of_nonneg_right hL h₁.le]
  have hh := pow_le_pow_left₀ (by positivity) ht 20
  rw [mul_pow,←exp_nat_mul,show (↑(20:ℕ):ℝ)*(L/20) = L by norm_num; ring] at hh
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)) hh

noncomputable def setup (L δ : ℝ) (hL : 2^20 ≤ L) (hδ : 0 ≤ δ) : Scale where
  L := L
  σ := (2^150*L^20)⁻¹
  s := (2^120*L^10)⁻¹
  δ := δ
  hL := hL
  hσ := tiny_sig hL
  hs := by
    have hh : 1 ≤ L := by linarith
    rw [inv_le_inv₀ (by positivity) (by positivity)]
    exact mul_le_mul (by norm_num) (pow_le_pow_right₀ hh (by decide)) (by positivity) (by positivity)
  small := by
    have hh : 1 ≤ L := by linarith
    exact inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hh))
  hδ := hδ

end Meter

end LongTails.Proofs.PowerMarginPanel
