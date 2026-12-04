import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticPracticalScale

noncomputable def angular (c : ℝ) := max 0 (1-2/c)

noncomputable def samples (n c ε : ℝ) := min n (max 1 (angular c*Real.log (2/ε))/ε)

noncomputable def scale (n c ε : ℝ) := max 0 (c-2)*(Real.log 2-ε)*samples n c ε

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

lemma large_margin_factor {c : ℝ} (hc : 100/49≤c) : 1/50≤angular c := by
  have hp : 0<c := by linarith
  apply le_trans _ (le_max_right _ _)
  have h : 2/c≤49/50 := (div_le_iff₀ hp).mpr (by linarith)
  linarith

lemma ordinary_upper {n c ε : ℝ} (hn : 1≤n) (hc : 100/49≤c) (hp : 0<ε) (he : ε<Real.log 2)
    (hd : 1/32≤Real.log 2-ε) :
    2144*c*min n (Real.log (2/ε)/ε)≤2^30*scale n c ε := by
  let M := min n (Real.log (2/ε)/ε)
  have cp : 0<c := by linarith
  have hm : 0≤M := le_min (zero_le_one.trans hn) (div_nonneg (zero_le_one.trans (logs hp he).1) hp.le)
  have hβ := large_margin_factor hc
  have hS : M/50≤samples n c ε := by
    have h := (mul_le_mul_of_nonneg_right hβ hm).trans (sample_bounds hn cp hp he).2.2
    linarith only [h]
  have hx : c/50≤max 0 (c-2) := by
    rw [←factor cp]
    linarith only [mul_le_mul_of_nonneg_left hβ cp.le]
  have h := mul_le_mul (mul_le_mul hx hd (by norm_num) (le_max_left _ _)) hS
    (by positivity : 0≤M/50) (mul_nonneg (le_max_left _ _) (by linarith : 0≤Real.log 2-ε))
  change 2144*c*M≤2^30*(max 0 (c-2)*(Real.log 2-ε)*samples n c ε)
  nlinarith only [h,mul_nonneg cp.le hm]

lemma near_upper {n c ε : ℝ} (hn : 1≤n) (hc : 0<c) (hp : 0<ε) (he : ε<Real.log 2)
    (hd : Real.log 2-ε≤1/32) :
    1024*c*(Real.log 2-ε)≤128+2^30*scale n c ε := by
  have dm := sub_pos.mpr he
  have hs := (sample_bounds hn hc hp he).1
  have S := mul_nonneg (le_max_left 0 (c-2)) dm.le
  have hle := mul_le_mul_of_nonneg_left hs S
  dsimp only [scale]
  rcases le_total c 4 with h|h
  · nlinarith only [hle,S,mul_le_mul h hd dm.le (by norm_num : (0:ℝ)≤4)]
  · have hh := mul_le_mul_of_nonneg_right (le_max_right 0 (c-2)) dm.le
    nlinarith only [hle,hh,mul_le_mul_of_nonneg_right h dm.le,dm]

lemma angular_upper {n c ε : ℝ} (hn : 1≤n) (hc : 2≤c) (hp : 0<ε) (he : ε<Real.log 2)
    (hd : 1/32≤Real.log 2-ε) : 2^24*angular c*samples n c ε≤2^30*scale n c ε := by
  have cp : 0<c := by linarith
  have hN := (sample_bounds hn cp hp he).1
  have hβ := (angular_range cp).1
  have S := mul_le_mul hc hd (by norm_num) cp.le
  have H := mul_le_mul_of_nonneg_right S (mul_nonneg hβ (zero_le_one.trans hN))
  dsimp [scale]; rw [←factor cp]
  nlinarith only [H,mul_nonneg hβ (zero_le_one.trans hN)]

end LongTails.Proofs.SeparableLogisticPracticalScale
