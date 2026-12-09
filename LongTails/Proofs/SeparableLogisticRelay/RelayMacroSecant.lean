import LongTails.Proofs.SeparableLogisticRelay.RelaySecant
import LongTails.Proofs.SeparableLogisticRelay.RelayChange
namespace LogisticUniformRelay
lemma physical_secant {d t v m:ℝ} {u D ρ z B E:ℝ}
    (angle:d∈Set.Icc (7/10:ℝ) 1) (ud:0≤u) (dp:0≤D) (rp:0≤ρ) (zp:0≤z) (bp:10000≤B) (ep:0≤E)
    (odds:u≤10*|t|) (gs:E≤(13*D+3*(u/B)+13*ρ+|t|+|v|)/1000000)
    (fast:|t+d*v|≤z/B+u/B+E+4*ρ) (middle:|m-d*t|≤11*D+u/B+E+4*ρ)
    (mode:|m|≤10*(|v|/B) ∨ |v|≤|m|/100000) :
    u≤6000*(D+ρ)+600*(z/B) ∧ |t|+|v|≤1300*(D+ρ)+130*(z/B):=by
  have b:0<B:=by linarith only [bp]
  have ub:0≤u/B:=div_nonneg ud b.le
  have zb:0≤z/B:=div_nonneg zp b.le
  have vb:0≤|v|/B:=div_nonneg (abs_nonneg _) b.le
  have gp:E≤(D+10*ρ)/100+(u/B)/100+(|t|+|v|)/1000:=by
    linarith only [gs,dp,rp,ub,abs_nonneg t,abs_nonneg v]
  have od:u≤16*|t|:=by linarith only [odds,abs_nonneg t]
  have gd:0≤d:=by linarith only [angle.1]
  have mul (x:ℝ):|d*x|=d*|x|:=by rw [abs_mul,abs_of_nonneg gd]
  have ti:|t|≤|t+d*v|+d*|v|:=by
    have h:=abs_sub (t+d*v) (d*v);rwa [add_sub_cancel_right,mul] at h
  have vi:d*|v|≤|t+d*v|+|t|:=by
    have h:=abs_sub (t+d*v) t;rwa [add_sub_cancel_left,mul] at h
  have tm:d*|t|≤|m|+|m-d*t|:=by
    have h:=abs_sub m (m-d*t);rwa [sub_sub_cancel,mul] at h
  have mt:|m|≤|m-d*t|+d*|t|:=by
    have h:=abs_add_le (m-d*t) (d*t);rwa [sub_add_cancel,mul] at h
  rcases mode with high|low
  · have h:=high_secant ud (abs_nonneg t) (abs_nonneg v) dp (show 0≤10*ρ by positivity) zp bp ep od gp
      (by nlinarith only [vi,fast,mul_le_mul_of_nonneg_right angle.1 (abs_nonneg v),rp,ep])
      (by nlinarith only [tm,high,middle,mul_le_mul_of_nonneg_right angle.1 (abs_nonneg t),dp,rp,ub,vb,ep])
    exact ⟨by linarith only [h.1,dp],by linarith only [h.2,dp]⟩
  · have h:=low_secant ud (abs_nonneg t) (abs_nonneg v) dp (show 0≤10*ρ by positivity) zp bp ep od gp
      (by nlinarith only [ti,fast,mul_le_mul_of_nonneg_right angle.2 (abs_nonneg v),ep,rp])
      (by nlinarith only [low,mt,middle,mul_le_mul_of_nonneg_right angle.2 (abs_nonneg t),dp,rp,ub,ep,abs_nonneg t])
    exact ⟨by linarith only [h.1,dp,rp,zb],by linarith only [h.2,dp,rp,zb]⟩
end LogisticUniformRelay
