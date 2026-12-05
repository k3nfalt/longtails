import LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits
import LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign
import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousCost

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor

open CentralDesign CentralUnits

noncomputable def donor (z y:ℝ) := (2:ℝ)^112*(y^3/z)
def boost (z y:ℝ) := y^5*z

lemma factors {z y:ℝ} (large:128≤z) (lo:z^2≤y) (hi:y≤z^4) :
    1≤donor z y ∧ donor z y≤z^28 ∧ 1≤boost z y ∧ boost z y≤z^21 ∧
    donor z y*boost z y=(2:ℝ)^112*y^8 := by
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have y1:1≤y:=(one_le_pow₀ z1).trans lo
  have yp:=zero_lt_one.trans_le y1
  have zy:z≤y:= (by simpa only [pow_one] using pow_le_pow_right₀ z1 (show 1≤2 by decide) : z≤z^2) |>.trans lo
  have y3:y≤y^3:=by simpa only [pow_one] using pow_le_pow_right₀ y1 (show 1≤3 by decide)
  have div:1≤y^3/z:=(one_le_div zp).mpr (zy.trans y3)
  have upper:y^3/z≤y^3:=div_le_self (pow_nonneg yp.le _) z1
  have pow:(2:ℝ)^112≤z^16:=by
    calc
      _ = (128:ℝ)^16:=by norm_num
      _ ≤ z^16:=pow_le_pow_left₀ (by norm_num) large _
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) div,?_,
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ y1) z1,?_,?_⟩
  · calc
      donor z y ≤ z^16*(z^4)^3 := mul_le_mul pow (upper.trans (pow_le_pow_left₀ yp.le hi _)) (div_nonneg (pow_nonneg yp.le _) zp.le) (pow_nonneg zp.le _)
      _ = z^28 := by ring
  · calc
      boost z y ≤ (z^4)^5*z := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ yp.le hi _) zp.le
      _ = z^21 := by ring
  · dsimp only [donor,boost];field_simp

lemma small_loss {z C y:ℝ} {d:ℕ} (large:100000000≤z) (cp:0≤C)
    (price:C≤2*y) (yl:z^2≤y) (yu:y≤z^4) (hd:(d:ℝ)≤z/10000) (big:z^2000000≤Real.exp (z/100)) :
    let V:=(4:ℝ)^d*(2*((2:ℝ)^d*(262144*C*donor z y)))
    (16*V*C)^2≤Real.exp (z/100) := by
  intro V
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have fc:donor z y≤z^28:=(factors (by linarith only [large]) yl yu).2.1
  have dn:0≤donor z y:=zero_le_one.trans (factors (by linarith only [large]) yl yu).1
  have cs:C≤z^5:=by nlinarith only [price,yu,mul_nonneg (show 0≤z-2 by linarith only [large]) (pow_nonneg zp.le 4)]
  have poly:32*(262144*C*donor z y)*C≤z^40:=by
    calc
      _ ≤ z*(z*z^5*z^28)*z^5:=by gcongr <;> linarith only [large]
      _ = z^40:=by ring
  have estimate:16*V*C≤(2:ℝ)^(3*d)*z^40:=by
    calc
      16*V*C=(2:ℝ)^(3*d)*(32*(262144*C*donor z y)*C):=by
        dsimp only [V]; rw [show (4:ℝ)^d=(2:ℝ)^(2*d) by rw [pow_mul];congr 1;norm_num,
          show 3*d=2*d+d by omega,pow_add];ring
      _ ≤ _:=mul_le_mul_of_nonneg_left poly (pow_nonneg (by norm_num) _)
  have non:0≤16*V*C:=by dsimp only [V];positivity
  have lg:=Real.log_le_log (pow_pos zp 160) (le_monomial z1 big (show 160≤2000000 by decide))
  rw [Real.log_pow,Real.log_exp] at lg
  have lm:=mul_le_mul_of_nonneg_left (show Real.log 2≤1 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg d : (0:ℝ)≤d)
  apply (pow_le_pow_left₀ non estimate 2).trans
  apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).mp
  rw [Real.log_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,Real.log_exp]
  push_cast at *
  linarith only [hd,lg,lm,show 0≤z from zp.le]

end LongTails.Proofs.SeparableLogisticIsotonic.CentralFactor
