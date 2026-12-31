import LongTails.Proofs.PowerMarginErosion

open Real MeasureTheory

namespace LongTails.Proofs.PowerMarginErosion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f g : Ω → ℝ} {C u : ℝ} {S : Set Ω}

lemma thin (hu : u ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hf : Integrable f μ) (hg : Integrable g μ)
    (hf' : ∀ a, 0 ≤ f a) (hy : 0 < ∫ a, f a ∂μ)
    (hs : MeasurableSet S) (hμ : 1/4 ≤ μ.real S)
    (hc : (∫ a in S, g a ∂μ) ≤ (∫ a, g a ∂μ)/100)
    (hh : ∀ a, g a ≤ C * exp (u/64) * f a^(1-u)) :
    (∫ a, g a ∂μ) ≤ C * (∫ a, f a ∂μ)^(1-u) := by
  let w (a : Ω) := 1 - (1-exp (-1)) * S.indicator (fun _ => (1:ℝ)) a
  let z (a : Ω) := g a - (1-exp (-u)) * S.indicator g a
  have hw : Integrable w μ := (integrable_const _).sub
    (((integrable_const _).indicator hs).const_mul _)
  have hz : Integrable z μ := hg.sub ((hg.indicator hs).const_mul _)
  have hp (a : Ω) : 0 ≤ w a := by
    by_cases ha : a ∈ S
    · simpa [w,ha] using (exp_pos (-1)).le
    · simp [w,ha]
  have hh' (a : Ω) : z a ≤ C * exp (u/64) * (w a ^ u * f a ^ (1-u)) := by
    by_cases ha : a ∈ S
    · simp only [z,w,Set.indicator_of_mem ha,mul_one,sub_sub_cancel,
        ←exp_mul,neg_one_mul]
      linarith only [mul_le_mul_of_nonneg_left (hh a) (exp_pos (-u)).le]
    · simpa [z,w,ha] using hh a
  have h := share_integral (by positivity) hu hf hz hw hy hh' hp hf'
  have hw' : (∫ a, w a ∂μ) ≤ 1-1/8 := by
    unfold w
    rw [integral_sub (integrable_const _)
      (((integrable_const _).indicator hs).const_mul _),integral_const_mul,
      integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one, integral_const,probReal_univ,one_smul]
    have he : exp (-1) ≤ 1/2 := by
      rw [exp_neg,inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.exp_one_gt_d9])
    nlinarith [measureReal_nonneg (μ:=μ) (s:=S)]
  by_cases hn : 0 ≤ ∫ a, g a ∂μ
  swap
  · exact (not_le.mp hn).le.trans (by positivity)
  have hz' : (1-u/100)*(∫ a, g a ∂μ) ≤ ∫ a, z a ∂μ := by
    unfold z
    rw [integral_sub hg ((hg.indicator hs).const_mul _), integral_const_mul,
      integral_indicator hs]
    have he := exp_le_one_iff.mpr (neg_nonpos.mpr hu.1)
    have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr he)
    linarith only [h₁,mul_le_mul_of_nonneg_right (add_one_le_exp (-u)) hn]
  have hb : exp (u/64)*(u*(∫ a, w a ∂μ)+(1-u)) ≤ 1-u/100 :=
    (mul_le_mul_of_nonneg_left (by nlinarith only [hu.1,hw'] :
      u*(∫ a, w a ∂μ)+(1-u) ≤ 1-u/8) (exp_pos _).le).trans (spare hu)
  apply le_of_mul_le_mul_left _ (show 0 < 1-u/100 by linarith [hu.2])
  refine hz'.trans (h.trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hC)
    (show 0 ≤ (∫ a, f a ∂μ)^(1-u) by positivity)]

end LongTails.Proofs.PowerMarginErosion
