import LongTails.Proofs.SeparableLogisticIsotonic.CalendarComparison
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
import LongTails.Proofs.SeparableLogisticIsotonic.CutNormalize
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
noncomputable section
open CalendarNumbers CalendarWindow CentralUnits
open LongTails.Algorithms.SeparableLogisticContactStep

def displacement (z C:ℝ):=max (spare z C) (C*Real.log C/z)
def comparison (z C:ℝ):=4096*(Real.log z)^2+65536*(spare z C*z/C)*Real.sqrt (z/C)

lemma guardsFor {n C ε z δ:ℝ} (X:Window n C ε z) (low:8589934592*z≤C) (cap:C≤z^2) (smallδ:64*δ≤C):
    let a:=Real.log z
    let l:=Real.log (131072*scale n C ε)
    let D:=max δ (C*Real.log C/z)
    let g:=32*Real.log C
    let u:=16*Real.sqrt (z/C)
    let J:=⌈16*z⌉₊
    1≤a ∧ 1≤Real.log C ∧ Real.log C≤2*a ∧ z≤l ∧ l≤5*z ∧
      1≤D ∧ 64*D≤C ∧ 24*Real.log C≤D ∧ g*C≤64*D*l ∧
      0<u ∧ u≤1/16 ∧ 32*l≤C*u^2 ∧ 12*(2*C)≤Real.exp (g/8) ∧
      64*(2*C)≤Real.exp (g/2) ∧ (2*C+5)^2≤Real.exp g ∧
      2*C*Real.exp l<(2:ℝ)^(J+1) ∧
      8*(2*((⌈2*C⌉₊:ℝ)+1)*((J:ℝ)+2)^2)≤z^5:=by
  intro a l D g u J
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have c128:128≤C:=by linarith only [low,X.large]
  have cp:0<C:=by linarith only [c128]
  have zC:z≤C:=by linarith only [low,zp]
  have a1:1≤a:=(Real.le_log_iff_exp_le zp).mpr (by linarith only [X.large,Real.exp_one_lt_d9])
  have one:1≤Real.log C:=a1.trans (Real.log_le_log zp zC)
  have caplog:Real.log C≤2*a:=by simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log cp cap
  have ten:Real.log (1024:ℝ)≤10:=by rw [show (1024:ℝ)=2^10 by norm_num,Real.log_pow];push_cast;linarith only [Real.log_two_lt_d9]
  have small:128*a≤z:=by
    have raw:=Real.log_le_sub_one_of_pos (div_pos zp (by norm_num:0<(1024:ℝ)))
    rw [Real.log_div zp.ne' (by norm_num)] at raw
    dsimp only [a];linarith only [raw,ten,X.large]
  obtain ⟨_,nh,_,_,lg⟩:=CalendarWindow.bounds X.log X.large X.pop X.acc X.left X.right X.floor X.top
  have hp:=X.pop.trans_le nh
  have left:z≤l:=X.log ▸ Real.log_le_log X.pop (by linarith only [nh,hp.le])
  have right:l≤5*z:=by
    dsimp only [l];rw [Real.log_mul (by norm_num) hp.ne',show (131072:ℝ)=2^17 by norm_num,Real.log_pow]
    push_cast;linarith only [lg,X.large,Real.log_two_lt_d9]
  have cn:=zero_le_one.trans one
  have D0:C*Real.log C/z≤D:=le_max_right ..
  have D1:δ≤D:=le_max_left ..
  have Dlow:24*Real.log C≤D:=by
    apply le_trans _ D0
    rw [le_div_iff₀ zp];nlinarith only [mul_le_mul_of_nonneg_right low cn,mul_nonneg zp.le cn]
  have dn:0≤D:=by linarith only [Dlow,cn]
  have Dcap:64*D≤C:=by
    by_cases h:δ≤C*Real.log C/z
    · change 64*max _ _≤C;rw [max_eq_right h,←mul_div_assoc,div_le_iff₀ zp];nlinarith only [mul_le_mul_of_nonneg_left caplog cp.le,mul_le_mul_of_nonneg_left small cp.le]
    · change 64*max _ _≤C;rw [max_eq_left (le_of_not_ge h)];linarith only [smallδ]
  have slope:g*C≤64*D*l:=by
    dsimp only [g]
    have debit: C*Real.log C≤D*z:=(div_le_iff₀ zp).mp D0
    nlinarith only [debit,mul_le_mul_of_nonneg_left left dn,mul_nonneg dn zp.le]
  have rt:0<Real.sqrt (z/C):=Real.sqrt_pos.mpr (div_pos zp cp)
  have sq: (Real.sqrt (z/C))^2*C=z:=by rw [Real.sq_sqrt (div_nonneg zp.le cp.le),div_mul_cancel₀ _ cp.ne']
  have step:u≤1/16:=by
    have bound:z/C≤(1/256)^2:=by rw [div_le_iff₀ cp];nlinarith only [low,zp.le]
    have root:Real.sqrt (z/C)≤1/256:=by nlinarith only [Real.sq_sqrt (div_nonneg zp.le cp.le),bound,rt.le]
    dsimp only [u];linarith only [root]
  have stiff:32*l≤C*u^2:=by dsimp only [u];nlinarith only [right,sq,zp.le]
  have e4:Real.exp (g/8)=C^4:=by dsimp only [g];rw [show 32*Real.log C/8=(4:ℕ)*Real.log C by norm_num;ring,Real.exp_nat_mul,Real.exp_log cp]
  have e16:Real.exp (g/2)=C^16:=by dsimp only [g];rw [show 32*Real.log C/2=(16:ℕ)*Real.log C by norm_num;ring,Real.exp_nat_mul,Real.exp_log cp]
  have e32:Real.exp g=C^32:=by dsimp only [g];rw [show (32:ℝ)=(32:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log cp]
  have c1:1≤C:=by linarith only [c128]
  have c2:128*C≤C^2:=by nlinarith only [mul_le_mul_of_nonneg_right c128 cp.le]
  have cu:2*C+5≤C^2:=by linarith only [c2,c128]
  have jfloor:16*z≤(J:ℝ):=Nat.le_ceil _
  have cells:2*C*Real.exp l<(2:ℝ)^(J+1):=by
    apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_mul (by norm_num) cp.ne',Real.log_exp,Real.log_pow,Nat.cast_add_one]
    have two:1/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_left two (Nat.cast_nonneg (α:=ℝ) J),right,jfloor,caplog,small,X.large,Real.log_two_lt_d9]
  have jcap:(J:ℝ)+2≤18*z:=by linarith only [Nat.ceil_lt_add_one (show 0≤16*z by positivity),X.large]
  have cc:((⌈2*C⌉₊:ℝ)+1)≤4*z^2:=by linarith only [Nat.ceil_lt_add_one (show 0≤2*C by positivity),cap,one_le_pow₀ (n:=2) z1]
  have terms:=mul_le_mul cc (pow_le_pow_left₀ (by positivity:(0:ℝ)≤(J:ℝ)+2) jcap 2) (sq_nonneg _) (by positivity)
  refine ⟨a1,one,caplog,left,right,by linarith only [Dlow,one],Dcap,Dlow,slope,by dsimp only [u];positivity,step,stiff,?_,?_,?_,cells,?_⟩
  · rw [e4];exact (by linarith only [c2,cp.le]:12*(2*C)≤C^2).trans (pow_le_pow_right₀ c1 (by decide))
  · rw [e16];exact (by linarith only [c2]:64*(2*C)≤C^2).trans (pow_le_pow_right₀ c1 (by decide))
  · rw [e32];exact (pow_le_pow_left₀ (by positivity) cu 2).trans ((by rw [←pow_mul];exact pow_le_pow_right₀ c1 (by decide:2*2≤32)))
  · nlinarith only [terms,mul_le_mul_of_nonneg_right (show 21000≤z by linarith only [X.large]) (pow_nonneg zp.le 4),pow_nonneg zp.le 4]
lemma guards {n C ε z:ℝ} (X:Window n C ε z) (low:8589934592*z≤C) (cap:C≤z^2):
    let a:=Real.log z
    let l:=Real.log (131072*scale n C ε)
    let D:=displacement z C
    let g:=32*Real.log C
    let u:=16*Real.sqrt (z/C)
    let J:=⌈16*z⌉₊
    1≤a ∧ 1≤Real.log C ∧ Real.log C≤2*a ∧ z≤l ∧ l≤5*z ∧
      1≤D ∧ 64*D≤C ∧ 24*Real.log C≤D ∧ g*C≤64*D*l ∧
      0<u ∧ u≤1/16 ∧ 32*l≤C*u^2 ∧ 12*(2*C)≤Real.exp (g/8) ∧
      64*(2*C)≤Real.exp (g/2) ∧ (2*C+5)^2≤Real.exp g ∧
      2*C*Real.exp l<(2:ℝ)^(J+1) ∧
      8*(2*((⌈2*C⌉₊:ℝ)+1)*((J:ℝ)+2)^2)≤z^5:=by
  have zp:0≤z:=by linarith only [X.large]
  have free:spare z C≤1024*z:=(min_le_left _ _).trans (div_le_self (by positivity) (RadixReserve.positive z C))
  exact guardsFor X low cap (by linarith only [low,free,zp])

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
