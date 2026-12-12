import LongTails.Proofs.SeparableLogisticModerateHorizon

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticModerateHorizon

namespace LongTails.Proofs.SeparableLogisticModerateScale

lemma tail (x : ℝ) : x*Real.exp (-(x/8)) ≤ 16*Real.exp (-(x/16)) := by
  have h := Real.add_one_le_exp (x/16)
  have he : Real.exp (-(x/8))=Real.exp (-(x/16))*Real.exp (-(x/16)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [he]
  have hc : x*Real.exp (-(x/16)) ≤ 16 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    linarith
  nlinarith only [mul_le_mul_of_nonneg_right hc (Real.exp_pos (-(x/16))).le]

end LongTails.Proofs.SeparableLogisticModerateScale
