import LongTails.Proofs.SeparableLogisticFourthDisplacement

namespace LongTails.Proofs.SeparableLogisticFourthPrice

lemma joint {D dx dy dz xy Z f a b T β τ : ℝ} (dxn : 0≤dx) (dyn : 0≤dy) (dzn : 0≤dz)
    (an : 0≤a) (bn : 0≤b) (tn : 0≤T) (bad : 0≤β) (tol : 0≤τ)
    (fl : 99/100≤f) (fu : f≤1) (weak : xy≤τ-β)
    (left : 9/10≤1-dx+xy) (right : 9/10≤1-dy+xy)
    (identity : D=dx+dy+dz-2*(xy+Z))
    (touch : T+f*Z+a*(1-dx+xy)+b*(1-dy+xy)≤3*τ+β/2) :
    dx+dy+dz+β+a+b+T≤2*(D+10*τ) := by
  have fn : 0≤f := by linarith only [fl]
  have lo:=mul_le_mul_of_nonneg_right fl (add_nonneg (add_nonneg dxn dyn) dzn)
  have cost:=mul_le_mul_of_nonneg_left weak fn
  have neg:=mul_le_mul_of_nonneg_right fl bad
  have noise:=mul_le_mul_of_nonneg_right fu tol
  have pay:=mul_le_mul_of_nonneg_left left an
  have pay':=mul_le_mul_of_nonneg_left right bn
  have debit : (9/10)*(dx+dy+dz+β+a+b+T)≤f*D+8*τ := by
    nlinarith only [congrArg (fun d:ℝ=>f*d) identity,lo,cost,neg,noise,pay,pay',touch,tn,an,bn,dxn,dyn,dzn,bad]
  have dpos : 0≤D+9*τ := by
    by_contra! no
    nlinarith only [mul_lt_mul_of_pos_left no (lt_of_lt_of_le (by norm_num : (0:ℝ)<99/100) fl),
      debit,mul_le_mul_of_nonneg_right fl tol,dxn,dyn,dzn,bad,an,bn,tn,tol]
  by_cases dp : 0≤D
  · nlinarith only [debit,mul_le_mul_of_nonneg_right fu dp,dxn,dyn,dzn,an,bn,tn,bad,tol]
  · have rev:=mul_le_mul_of_nonneg_right fl (neg_nonneg.mpr (le_of_not_ge dp))
    nlinarith only [debit,rev,dxn,dyn,dzn,bad,an,bn,tn,dpos,tol]

end LongTails.Proofs.SeparableLogisticFourthPrice
