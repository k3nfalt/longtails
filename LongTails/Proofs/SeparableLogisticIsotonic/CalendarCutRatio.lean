import LongTails.Proofs.SeparableLogisticIsotonic.CalendarCutScale
import LongTails.Proofs.SeparableLogisticIsotonic.CutTypical
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
noncomputable section
open CalendarNumbers CutTree CutTransfer CutNormalize
open LongTails.Algorithms.SeparableLogisticContactStep

lemma cutoffBoundFor {n C ε z δ:ℝ} (X:Window n C ε z) (np:1≤n) (low:8589934592*z≤C) (cap:C≤z^2) (dp:0≤δ) (dcap:64*δ≤C):
    scale n (C-δ) ε≤4*Real.exp (4096*(Real.log z)^2+65536*(δ*z/C)*Real.sqrt (z/C))*scale n C ε:=by
  let D:=max δ (C*Real.log C/z)
  let d:=δ
  let a:=Real.log z
  let g:=32*Real.log C
  let u:=16*Real.sqrt (z/C)
  let l:=Real.log (131072*scale n C ε)
  let J:=⌈16*z⌉₊
  let B:=2*((⌈2*C⌉₊:ℝ)+1)*((J:ℝ)+2)^2
  let R:=8*C*Real.exp (512*D*l/C*u+2*Real.log C*Real.log (8*B))
  let M:=Real.exp (4*g*Real.log C)
  let T:=4096*(Real.log z)^2+65536*(δ*z/C)*Real.sqrt (z/C)
  obtain ⟨a1,log1,top,left,right,D1,dc,time,slope,up,ut,stiff,res1,res2,res3,cells,card⟩:=guardsFor X low cap dcap
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have c1:1≤C:=by linarith only [low,X.large]
  have cp:=zero_lt_one.trans_le c1
  have an:0≤a:=zero_le_one.trans a1
  have ln:0≤Real.log C:=zero_le_one.trans log1
  have hp:=X.pop.trans_le (Balance.crossing np c1 X.acc).1
  have rr:=geometric J c1 (z1.trans left) (by dsimp only [g];linarith only [log1]:8≤g) D1 dc time slope up ut stiff res1 res2 res3 cells
  change W (Real.exp l) C≤R*W (M*Real.exp l) (C-D) at rr
  rw [show Real.exp l=131072*scale n C ε from Real.exp_log (by positivity)] at rr
  have b1:1≤B:=by
    dsimp only [B];have js:=sq_nonneg (J:ℝ)
    nlinarith only [js,Nat.cast_nonneg (α:=ℝ) J,Nat.cast_nonneg (α:=ℝ) ⌈2*C⌉₊,mul_nonneg (Nat.cast_nonneg (α:=ℝ) ⌈2*C⌉₊) (sq_nonneg ((J:ℝ)+2))]
  have bl:0≤Real.log (8*B):=Real.log_nonneg (by linarith only [b1])
  have bh:Real.log (8*B)≤5*a:=by simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by linarith only [b1]:0<8*B) card
  have dn:0≤D:=zero_le_one.trans D1
  have l0:0≤l:=zp.le.trans left
  have m1:1≤M:=Real.one_le_exp (by dsimp only [g];positivity)
  have r1:1≤R:=by
    dsimp only [R]
    apply one_le_mul_of_one_le_of_one_le (by linarith only [c1]) (Real.one_le_exp (by positivity))
  have target:=transfer np X.acc c1 (show 1≤C-D by linarith only [dc,D1]) (sub_le_self _ dn) m1 r1 rr
  change scale n (C-D) ε≤2*max M R*scale n C ε at target
  have root:0≤Real.sqrt (z/C):=Real.sqrt_nonneg _
  have term:0≤(d*z/C)*Real.sqrt (z/C):=by dsimp only [d];positivity
  have m:M≤Real.exp T:=by
    apply Real.exp_le_exp.mpr
    have power:=pow_le_pow_left₀ ln top 2
    change 4*(32*Real.log C)*Real.log C≤4096*a^2+65536*(d*z/C)*Real.sqrt (z/C)
    nlinarith only [power,term,sq_nonneg a]
  have r:R≤Real.exp T:=by
    have scale:512*D*l/C*u≤40960*(d*z/C)*Real.sqrt (z/C)+160*Real.log C:=by
      have first:512*D*l/C*u≤512*D*(5*z)/C*u:=by gcongr
      apply first.trans
      by_cases charged:C*Real.log C/z≤d
      · have eq:D=d:=max_eq_left charged
        rw [eq];dsimp only [u];nlinarith only [ln,show 512*d*(5*z)/C*(16*Real.sqrt (z/C))=40960*(d*z/C)*Real.sqrt (z/C) by ring]
      · have eq:D=C*Real.log C/z:=max_eq_right (le_of_not_ge charged)
        rw [eq,show 512*(C*Real.log C/z)*(5*z)/C=2560*Real.log C by field_simp;ring]
        nlinarith only [mul_le_mul_of_nonneg_right ut ln,term]
    have base:Real.log (8*C)≤5*a:=by
      rw [Real.log_mul (by norm_num) cp.ne',show (8:ℝ)=2^3 by norm_num,Real.log_pow]
      push_cast;linarith only [top,a1,Real.log_two_lt_d9]
    apply (Real.log_le_log_iff (zero_lt_one.trans_le r1) (Real.exp_pos _)).mp
    dsimp only [R];rw [Real.log_mul (by positivity) (Real.exp_ne_zero _),Real.log_exp,Real.log_exp]
    change _≤4096*a^2+65536*(d*z/C)*Real.sqrt (z/C)
    nlinarith only [base,scale,top,mul_le_mul top bh bl (by linarith only [an]:0≤2*a),term,mul_nonneg an (sub_nonneg.mpr a1),sq_nonneg a]
  have cut:=CutTypical.nearby np X.acc (show 1≤C-D by linarith only [dc,D1])
    (show C-D≤C-d by linarith only [show d≤D from le_max_left ..]) (show C-d≤2*(C-D) by linarith only [dc,D1,dp])
  have two:scale n (C-d) ε≤2*scale n (C-D) ε:=by
    have p:=mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num:(1:ℝ)≤2) cut) X.pop.le
    unfold scale;rw [pow_succ] at p;nlinarith only [p]
  nlinarith only [two,target,mul_le_mul_of_nonneg_right (max_le m r) hp.le]
lemma cutoffBound {n C ε z:ℝ} (X:Window n C ε z) (np:1≤n) (low:8589934592*z≤C) (cap:C≤z^2):
    scale n (C-spare z C) ε≤4*Real.exp (comparison z C)*scale n C ε:=by
  have zp:0≤z:=by linarith only [X.large]
  have dp:0≤spare z C:=(prices X.large low).1.le
  have free:spare z C≤1024*z:=(min_le_left _ _).trans (div_le_self (by positivity) (RadixReserve.positive z C))
  exact cutoffBoundFor X np low cap dp (by linarith only [low,free,zp])

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarPitch
