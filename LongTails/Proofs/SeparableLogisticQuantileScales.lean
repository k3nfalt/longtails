import LongTails.Algorithms.SeparableLogisticDistributionRate
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticQuantileScales

open LongTails.Algorithms.SeparableLogisticDistributionRate

lemma calibration {g n H : ℝ} (hg : 0 < g) (hg' : g ≤ 1) (hn : 1 ≤ n) (hH : n ≤ H) :
    let V := scale g n H
    1 ≤ V ∧ (V=1 ∨ ∃ k : ℕ,
      (1+g/32)*((1+g/32)^k) ≥ V ∧
      (2:ℝ)^(2*k)*(n/(16*(H*V))) ≤ 1/4 ∧
      2*(Real.log (256*(H*V))/((H*V)/n)) ≤ g*((1/4)/2^(2*k))) := by
  let X := g*H/(128*n*Real.log (16*H))
  let r := 1+g/32
  let V := scale g n H
  have h₀ : 1 ≤ H := hn.trans hH
  have hn' : 0 < n := by linarith
  have hH' : 0 < H := by linarith
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hr : 1 ≤ r := by dsimp [r]; linarith
  have hr' : 0 < r := by linarith
  have hles : Real.log r ≤ Real.log 4 := Real.log_le_log hr' (by dsimp [r]; linarith)
  have hL : 1 ≤ Real.log (16*H) := by
    have h := Real.log_le_log (by norm_num : 0 < (2:ℝ)^2) (by nlinarith only [h₀] : (2:ℝ)^2 ≤ 16*H)
    rw [Real.log_pow] at h; norm_num at h; linarith [Real.log_two_gt_d9]
  have hL' : 0 < Real.log (16*H) := by linarith
  by_cases hx : X ≤ 1
  · have he : V=1 := by change (max 1 X)^_=1; rw [max_eq_left hx,Real.one_rpow]
    exact ⟨he.ge,Or.inl he⟩
  have hX : 1 < X := lt_of_not_ge hx
  have hX' : 0<X := by linarith
  have hb : 0 ≤ Real.log X/Real.log 4 := div_nonneg (Real.log_nonneg hX.le) h4.le
  let k := ⌊Real.log X/Real.log 4⌋₊
  have hlog : Real.log V = Real.log r*(Real.log X/Real.log 4) := by
    change Real.log ((max 1 X)^(Real.log r/Real.log 4))=_
    rw [max_eq_right hX.le,Real.log_rpow hX']; ring
  have hVp : 0 < V := by change 0 < (max 1 X)^_; exact Real.rpow_pos_of_pos (lt_max_of_lt_left zero_lt_one) _
  have hV : 1 ≤ V := by
    apply (Real.log_le_log_iff zero_lt_one hVp).mp
    rw [Real.log_one,hlog]; exact mul_nonneg (Real.log_nonneg hr) hb
  have hVX : V ≤ X := by
    apply (Real.log_le_log_iff hVp hX').mp; rw [hlog]
    have h := mul_le_mul_of_nonneg_right hles hb
    convert h using 1; field_simp
  have hXH : X ≤ H := by
    dsimp only [X]; rw [div_le_iff₀ (by positivity)]
    have hp := mul_le_mul hn hL zero_le_one hn'.le
    nlinarith only [mul_le_mul_of_nonneg_right hg' hH'.le,mul_le_mul_of_nonneg_left hp hH'.le,hH']
  have hk : (4:ℝ)^k ≤ X := by
    apply (Real.log_le_log_iff (by positivity) hX').mp
    rw [Real.log_pow]
    exact (le_div_iff₀ h4).mp (Nat.floor_le hb)
  have hpow : (2:ℝ)^(2*k) = 4^k := by rw [pow_mul]; norm_num
  have hj : V ≤ r*r^k := by
    apply (Real.log_le_log_iff hVp (by positivity)).mp
    rw [hlog,Real.log_mul hr'.ne' (pow_pos hr' _).ne',Real.log_pow]
    have hf := Nat.lt_floor_add_one (Real.log X/Real.log 4)
    change Real.log X/Real.log 4 < (k:ℝ)+1 at hf
    nlinarith only [mul_le_mul_of_nonneg_left hf.le (Real.log_nonneg hr)]
  have hweight := (le_div_iff₀ (by positivity : 0 < 128*n*Real.log (16*H))).mp hk
  have hHV := mul_pos hH' hVp
  have hh : H ≤ H*V := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hV hH'.le
  have ht : Real.log (256*(H*V)) ≤ 2*Real.log (16*H) := by
    rw [show (2:ℝ)*Real.log (16*H)=Real.log ((16*H)^2) by rw [Real.log_pow]; norm_num]
    apply Real.log_le_log (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left (hVX.trans hXH) hH'.le]
  refine ⟨hV,Or.inr ⟨k,hj,?_,?_⟩⟩
  · change (2:ℝ)^(2*k)*(n/(16*(H*V))) ≤ 1/4
    rw [hpow,mul_div_assoc',div_le_iff₀ (by positivity)]
    have hh' := mul_le_mul_of_nonneg_left hL (show 0 ≤ 4^k*n by positivity)
    nlinarith only [hweight,hh',hh,hHV,mul_nonneg (show 0 ≤ (4:ℝ)^k by positivity) hn'.le,mul_le_mul_of_nonneg_right hg' hH'.le]
  · change 2*(Real.log (256*(H*V))/((H*V)/n)) ≤ g*((1/4)/2^(2*k))
    rw [hpow,div_div_eq_mul_div,mul_div_assoc',mul_div_assoc',div_le_div_iff₀ hHV (show 0 < (4:ℝ)^k by positivity)]
    have hl := mul_le_mul_of_nonneg_right ht (show 0 ≤ n*4^k by positivity)
    have hh' := mul_le_mul_of_nonneg_left hh hg.le
    nlinarith only [hweight,hl,hh',mul_nonneg (by positivity : 0 ≤ (4:ℝ)^k*n) hL'.le]

end LongTails.Proofs.SeparableLogisticQuantileScales
