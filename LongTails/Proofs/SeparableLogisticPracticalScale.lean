import LongTails.Algorithms.SeparableLogisticPracticalScale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPracticalScale

export LongTails.Algorithms.SeparableLogisticPracticalScale (angular samples scale)

lemma logs {ε : ℝ} (hp : 0<ε) (he : ε<Real.log 2) : 1≤Real.log (2/ε) ∧ ε<1 := by
  have h₀ : ε<7/10 := he.trans (by linarith only [Real.log_two_lt_d9])
  have h₁ : Real.exp 1 < 11/4 := by linarith only [Real.exp_one_lt_d9]
  constructor
  · rw [Real.le_log_iff_exp_le (by positivity),le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right h₁.le hp.le,h₀]
  · linarith

lemma angular_range {c : ℝ} (hc : 0<c) : 0≤angular c ∧ angular c≤1 := by
  refine ⟨le_max_left _ _,max_le zero_le_one ?_⟩
  linarith only [div_pos (by norm_num : (0:ℝ)<2) hc]

lemma factor {c : ℝ} (hc : 0<c) : c*angular c=max 0 (c-2) := by
  rw [angular,mul_max_of_nonneg _ _ hc.le,mul_zero]
  congr 1
  field_simp

lemma angular_eq {c : ℝ} (hc : 2≤c) : angular c=1-2/c := by
  have hp : 0<c := by linarith
  exact max_eq_right (sub_nonneg.mpr ((div_le_one hp).mpr hc))

lemma sample_bounds {n c ε : ℝ} (hn : 1≤n) (hc : 0<c) (hp : 0<ε) (he : ε<Real.log 2) :
    1≤samples n c ε ∧ samples n c ε≤min n (Real.log (2/ε)/ε) ∧
      angular c*min n (Real.log (2/ε)/ε)≤samples n c ε := by
  obtain ⟨hl,he'⟩ := logs hp he
  obtain ⟨hb,hb'⟩ := angular_range hc
  have hL : 0≤Real.log (2/ε) := by linarith
  refine ⟨le_min hn ?_,min_le_min_left _ ?_,le_min ?_ ?_⟩
  · apply (le_div_iff₀ hp).mpr
    exact (show 1*ε≤1 by linarith).trans (le_max_left _ _)
  · apply div_le_div_of_nonneg_right _ hp.le
    exact max_le hl ((mul_le_mul_of_nonneg_right hb' hL).trans_eq (one_mul _))
  · apply (mul_le_mul_of_nonneg_left (min_le_left _ _) hb).trans
    simpa using mul_le_mul_of_nonneg_right hb' (zero_le_one.trans hn)
  · apply (mul_le_mul_of_nonneg_left (min_le_right _ _) hb).trans
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right (le_max_right _ _) hp.le

end LongTails.Proofs.SeparableLogisticPracticalScale
