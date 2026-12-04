import LongTails.Proofs.SeparableLogisticIsotonic.CutNormalize
import LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve
import LongTails.Proofs.SeparableLogisticIsotonic.CentralBand

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutThreeHalves

open LongTails.Algorithms.SeparableLogisticContactStep CutTree CutTransfer CutNormalize

lemma bounds {t:ℝ} (big:1000000≤t):
    let z:=t^4
    let c:=t^6
    let a:=Real.log t
    let w:=1+a/4
    let D:=100*z/w
    let g:=128*a
    2147483648*z≤c ∧ 1≤c ∧ 10000000000≤z ∧
    RadixReserve.width z c=w ∧ 8≤g ∧ 1≤D ∧ 64*D≤c ∧ 24*Real.log c≤D ∧
    g*c≤64*D*z ∧ Real.log c≤z/100 ∧ 12*(2*c)≤Real.exp (g/8) ∧
    64*(2*c)≤Real.exp (g/2) ∧ (2*c+5)^2≤Real.exp g := by
  intro z c a w D g
  have t1:1≤t:=by linarith only [big]
  have t0:=zero_lt_one.trans_le t1
  have a1:1≤a:=by
    dsimp only [a];apply (Real.le_log_iff_exp_le t0).mpr
    linarith only [big,Real.exp_one_lt_d9]
  have atBound:a≤t-1:=Real.log_le_sub_one_of_pos t0
  have w1:1≤w:=by dsimp only [w];linarith only [a1]
  have wt:w≤t:=by dsimp only [w];linarith only [atBound,t1]
  have w0:=zero_lt_one.trans_le w1
  have t2:(1000000:ℝ)^2≤t^2:=by gcongr
  have t4:(1000000:ℝ)^4≤t^4:=by gcongr
  have tz:t≤z:=by dsimp only [z];simpa only [pow_one] using (pow_le_pow_right₀ t1 (show 1≤4 by decide))
  have z1:1≤z:=t1.trans tz
  have top:t^3≤z:=pow_le_pow_right₀ t1 (by norm_num : 3≤4)
  have p:(100:ℝ)*t^3≤D:=by
    apply (le_div_iff₀ w0).mpr
    nlinarith only [mul_le_mul_of_nonneg_left wt (show 0≤100*t^3 by positivity),show 100*t^3*t=100*z by dsimp [z];ring]
  have du:D≤100*z:=div_le_self (by positivity) w1
  have cc:Real.log c=6*a:=by dsimp [c,a];rw [Real.log_pow];norm_num
  have grow:2147483648*z≤c:=by dsimp [z,c];nlinarith only [mul_le_mul_of_nonneg_right (show (2147483648:ℝ)≤t^2 by norm_num at t2;linarith only [t2]) (show 0≤t^4 by positivity)]
  have wz:RadixReserve.width z c=w:=by
    have rt:Real.sqrt c=t^3:=by dsimp [c];rw [show t^6=(t^3)^2 by ring,Real.sqrt_sq (by positivity)]
    rw [RadixReserve.width,rt,show z/t^3=t by dsimp [z];field_simp,max_eq_right (show 0≤Real.log t by exact Real.log_nonneg t1)]
  have t3:t≤t^3:=by simpa only [pow_one] using pow_le_pow_right₀ t1 (show 1≤3 by decide)
  have cgr:g*c≤64*D*z:=by
    have bound:g≤128*t:=by dsimp [g];linarith only [atBound]
    have hval:0≤c:=by dsimp [c];positivity
    have hh:0≤z:=by dsimp [z];positivity
    nlinarith only [mul_le_mul_of_nonneg_right bound hval,mul_le_mul_of_nonneg_right p hh,
      show t*c=t^7 by dsimp [c];ring,show t^3*z=t^7 by dsimp [z];ring,
      show (0:ℝ)≤t^7 by positivity]
  have e8:Real.exp (g/8)=t^16:=by dsimp [g,a];rw [show 128*Real.log t/8=(16:ℕ)*Real.log t by norm_num;ring,Real.exp_nat_mul,Real.exp_log t0]
  have e2:Real.exp (g/2)=t^64:=by dsimp [g,a];rw [show 128*Real.log t/2=(64:ℕ)*Real.log t by norm_num;ring,Real.exp_nat_mul,Real.exp_log t0]
  have eg:Real.exp g=t^128:=by dsimp [g,a];rw [show (128:ℝ)=(128:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log t0]
  have cr:c≤t^7:=pow_le_pow_right₀ t1 (by norm_num : 6≤7)
  have c1:1≤c:=one_le_pow₀ t1
  refine ⟨grow,c1,?_,wz,?_,?_,?_,?_,cgr,?_,?_,?_,?_⟩
  · dsimp [z];norm_num at t4;linarith only [t4]
  · dsimp [g];linarith only [a1]
  · linarith only [p,t3,t1]
  · linarith only [du,grow,z1]
  · rw [cc];have tt:t^3≥2*t:=by nlinarith only [mul_le_mul_of_nonneg_right (show (2:ℝ)≤t^2 by norm_num at t2;linarith only [t2]) t0.le]
    linarith only [p,tt,atBound,t1]
  · rw [cc];have more:600*t≤z:=by
      dsimp only [z];nlinarith only [mul_le_mul_of_nonneg_right (show (600:ℝ)≤t^3 by linarith only [t3,big]) t0.le]
    linarith only [more,atBound]
  · rw [e8];apply le_trans _ (pow_le_pow_right₀ t1 (by norm_num : 7≤16))
    dsimp [c];nlinarith only [mul_le_mul_of_nonneg_right (show (24:ℝ)≤t by linarith only [big]) (show 0≤t^6 by positivity)]
  · rw [e2];apply le_trans _ (pow_le_pow_right₀ t1 (by norm_num : 7≤64))
    dsimp [c];nlinarith only [mul_le_mul_of_nonneg_right (show (128:ℝ)≤t by linarith only [big]) (show 0≤t^6 by positivity)]
  · rw [eg];apply le_trans _ (pow_le_pow_right₀ t1 (by norm_num : 14≤128))
    have one:2*c+5≤t^7:=by dsimp [c] at *;nlinarith only [c1,mul_le_mul_of_nonneg_right (show (7:ℝ)≤t by linarith only [big]) (show 0≤t^6 by positivity)]
    rw [show t^14=(t^7)^2 by ring];gcongr

end LongTails.Proofs.SeparableLogisticIsotonic.CutThreeHalves
