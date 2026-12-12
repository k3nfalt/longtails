import Mathlib.Tactic
namespace LogisticUniformRelay
lemma total_charge {B l r h:ℝ} (bp:10^50≤B) (_lw:0≤l) (lg:l≤Real.log B+12)
    (_reg:0≤r) (middle:r≤300*10^(-12:ℤ)*(9*B)+2) (far:h≤30*B):
    h*(1/10^20)+11*r*23+1100*l*(Real.log B+3)≤B/10^6:=by
  have b:0<B:=by linarith only [bp]
  have z:1≤Real.sqrt B:=by exact Real.one_le_sqrt.mpr (by linarith only [bp])
  have y:0<Real.sqrt B:=Real.sqrt_pos.mpr b
  have prod:0<Real.sqrt (Real.sqrt B)/1000:=by positivity
  have h:=Real.log_le_sub_one_of_pos prod
  rw [Real.log_div (ne_of_gt (Real.sqrt_pos.mpr y)) (by norm_num),Real.log_sqrt y.le,Real.log_sqrt b.le] at h
  have log1000:=Real.log_le_sub_one_of_pos (by norm_num :(0:ℝ)<1000)
  have slog:0≤Real.log B:=Real.log_nonneg (by linarith only [bp])
  have w:Real.sqrt (Real.sqrt B)≥10^12:=by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    norm_num at bp ⊢;linarith only [bp]
  have sl:Real.log B+12≤Real.sqrt (Real.sqrt B)/100:=by nlinarith only [h,log1000,w]
  have s2:=mul_le_mul (lg.trans sl) (show Real.log B+3≤Real.sqrt (Real.sqrt B)/100 by linarith only [sl]) (by linarith only [slog]) (by positivity)
  have w2:=Real.sq_sqrt y.le
  have s3:=Real.sq_sqrt b.le
  have k:10^20≤Real.sqrt B:=by apply (Real.le_sqrt (by positivity) (by positivity)).mpr;norm_num at bp ⊢; linarith only [bp]
  have s4:=mul_le_mul_of_nonneg_right k y.le
  norm_num at middle
  nlinarith only [far,middle,s2,w2,s3,s4,bp]
end LogisticUniformRelay
