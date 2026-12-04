import LongTails.Proofs.SeparableLogisticGridCalibration
import LongTails.Algorithms.SeparableLogisticDistributionRate

namespace LongTails.Proofs.SeparableLogisticGridScales

open LongTails.Algorithms.SeparableLogisticDistributionRate

lemma calibration {n H g : ℝ} (hg : 0<g) (hn : 1≤n) (hH : n≤H) :
    let V := gridScale g n H
    let h := H*V
    1≤V ∧ (V=1 ∨ ∃ d j : ℕ,64≤d ∧
      (2:ℝ)^(2*d*j)*(n/(16*h))≤1/4 ∧
      2^(2*d*j)*(2*(Real.log (256*h)/(h/n)))≤1/4 ∧
      Real.exp ((16384/(d:ℝ)^2)*(Real.sqrt (32*(2*d*j:ℕ))/g))*V^2 ≤ 2*(2:ℝ)^j) := by
  let X₀ := H/(128*n*Real.log (16*H))
  let X := max 1 X₀
  let V := gridScale g n H
  let h := H*V
  have hH' : 1≤H := hn.trans hH
  have hp : 0<H := zero_lt_one.trans_le hH'
  have hnp : 0<n := zero_lt_one.trans_le hn
  have hL : 1≤Real.log (16*H) := by
    have hh := Real.log_le_log (by norm_num : 0<(2:ℝ)^2) (by nlinarith only [hH'] : (2:ℝ)^2≤16*H)
    rw [Real.log_pow] at hh; norm_num at hh
    linarith only [hh,Real.log_two_gt_d9]
  have hLp := zero_lt_one.trans_le hL
  have hX : 1≤X := le_max_left _ _
  obtain ⟨hV,hVX,d,j,hd,hJ,hgain⟩ := SeparableLogisticGridCalibration.calibration hX hg
  change 1≤V at hV
  change V≤X at hVX
  refine ⟨hV,?_⟩
  by_cases hx : X₀≤1
  · exact Or.inl (by apply le_antisymm _ hV; simpa only [X,max_eq_left hx] using hVX)
  have heq : X=X₀ := max_eq_right (le_of_not_ge hx)
  have hbase : 2^⌊Real.log X/Real.log 2⌋₊ ≤ X := by
    apply (Real.log_le_log_iff (by positivity) (zero_lt_one.trans_le hX)).mp
    rw [Real.log_pow]
    exact (le_div_iff₀ (Real.log_pos (by norm_num))).mp
      (Nat.floor_le (div_nonneg (Real.log_nonneg hX) (Real.log_nonneg (by norm_num))))
  have hpow := (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hJ).trans hbase
  rw [heq] at hpow
  have hweights := (le_div_iff₀ (by positivity : 0<128*n*Real.log (16*H))).mp hpow
  have hXH : X≤H := by
    rw [heq]; dsimp only [X₀]; rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (mul_le_mul hn hL zero_le_one hnp.le) hp.le,hp]
  have hHV : H≤h := by simpa only [h,mul_one] using mul_le_mul_of_nonneg_left hV hp.le
  have hhp : 0<h := hp.trans_le hHV
  have hhlog : Real.log (256*h)≤2*Real.log (16*H) := by
    rw [show (2:ℝ)*Real.log (16*H)=Real.log ((16*H)^2) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    change 256*(H*V) ≤ _
    nlinarith only [mul_le_mul_of_nonneg_left (hVX.trans hXH) hp.le]
  refine Or.inr ⟨d,j,hd,?_,?_,hgain⟩
  · change _*(n/(16*h)) ≤ _
    rw [mul_div_assoc',div_le_iff₀ (by positivity)]
    have h' := mul_le_mul_of_nonneg_left hL (show 0≤(2:ℝ)^(2*d*j)*n by positivity)
    nlinarith only [h',hweights,hHV,mul_nonneg (show 0≤(2:ℝ)^(2*d*j) by positivity) hnp.le]
  · change _*(2*(Real.log (256*h)/(h/n))) ≤ _
    rw [div_div_eq_mul_div,mul_div_assoc',mul_div_assoc',div_le_iff₀ hhp]
    have h' := mul_le_mul_of_nonneg_right hhlog (show 0≤(2:ℝ)^(2*d*j)*n by positivity)
    nlinarith only [h',hweights,hHV,mul_nonneg (show 0≤(2:ℝ)^(2*d*j)*n by positivity) hLp.le]

end LongTails.Proofs.SeparableLogisticGridScales
