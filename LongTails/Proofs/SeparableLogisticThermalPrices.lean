import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticThermalPrices

lemma remove_scale {r y : ℝ} (rp : 1≤r) (yp : 0≤y) :
    1+Real.log (1+r*y)≤r*(1+Real.log (1+y)) := by
  have pos := zero_lt_one.trans_le rp
  have cap : 1+r*y≤r*(1+y) := by linarith only [rp]
  have lg := Real.log_le_log (by positivity : 0<1+r*y) cap
  rw [Real.log_mul pos.ne' (by positivity)] at lg
  have lp := Real.log_nonneg (by linarith only [yp] : 1≤1+y)
  nlinarith only [lg,Real.log_le_sub_one_of_pos pos,mul_le_mul_of_nonneg_right rp lp]

lemma mass_price {B c D Q t K : ℝ} (bp : 0≤B) (cp : 0<c) (_dn : 0≤D) (qn : 0≤Q)
    (kp : 0≤K) (base : 1≤2*c*D) (bound : D*t≤K*(1+Real.log (1+2*D*B*Q))) :
    t≤2*K*c*(1+Real.log (1+B/c)+Q) := by
  have pos : 0<D := by by_contra! neg;nlinarith only [mul_nonpos_of_nonneg_of_nonpos cp.le neg,base]
  let y := (B/c)*Q
  have yn : 0≤y := mul_nonneg (div_nonneg bp cp.le) qn
  have factor := remove_scale base yn
  have eq : (2*c*D)*y=2*D*B*Q := by dsimp only [y];field_simp
  rw [eq] at factor
  have up : 1+y≤(1+B/c)*(1+Q) := by
    dsimp only [y];linarith only [div_nonneg bp cp.le,qn]
  have lg := Real.log_le_log (by positivity : 0<1+y) up
  rw [Real.log_mul (by positivity) (by positivity)] at lg
  have add : Real.log (1+y)≤Real.log (1+B/c)+Q := by
    linarith only [lg,Real.log_le_sub_one_of_pos (by positivity : 0<1+Q)]
  apply (mul_le_mul_iff_right₀ pos).mp
  nlinarith only [bound,mul_le_mul_of_nonneg_left factor kp,mul_le_mul_of_nonneg_left add
    (by positivity : 0≤K*(2*c*D))]

lemma capped {B c D Q : ℝ} (cp : 2≤c) (bp : 0≤B) (qn : 0≤Q) (du : D≤2)
    (heat : B≤c^3) (mass : Q≤512*c) (dn : 0≤D) :
    1+Real.log (1+2*D*B*Q)≤16+4*Real.log c := by
  have pos : 0<c := by linarith only [cp]
  have large := one_le_pow₀ (n:=4) (by linarith only [cp] : 1≤c)
  have first := mul_le_mul_of_nonneg_right du (mul_nonneg bp qn)
  have second := mul_le_mul heat mass qn (pow_nonneg pos.le 3)
  have lim : 1+2*D*B*Q≤4096*c^4 := by nlinarith only [large,first,second]
  have logarithm := Real.log_le_log (by positivity : 0<1+2*D*B*Q) lim
  rw [Real.log_mul (by norm_num) (by positivity),show (4096:ℝ)=2^12 by norm_num,Real.log_pow,Real.log_pow] at logarithm
  norm_num only [Nat.cast_ofNat] at logarithm
  linarith only [logarithm,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

end LongTails.Proofs.SeparableLogisticThermalPrices
