import LongTails.Proofs.SeparableLogisticSparseCycle.Budget
import LongTails.Proofs.SeparableLogisticDimer.Comparison
import LongTails.Proofs.SeparableLogisticPairedClock.PowerCount

open Real LongTails.Proofs.SeparableLogisticDimer
namespace LongTails.Proofs.SeparableLogisticSparseCycle

lemma countUpper {n k:ℕ}(hp:0<n):
    (((n+k).choose n:ℕ):ℝ) ≤ (3*(1+(k:ℝ)/n))^n:=by
  have np:0<(n:ℝ):=by exact_mod_cast hp
  let u:=1+(k:ℝ)/n
  have up:0<u:=by dsimp only [u];positivity
  have eq:((n+k:ℕ):ℝ)=u*n:=by dsimp only [u];push_cast;field_simp
  have a:=Nat.choose_le_pow_div (α:=ℝ) n (n+k)
  rw [eq,mul_pow,mul_div_assoc] at a
  have b:=Real.pow_div_factorial_le_exp (n:ℝ) np.le n
  have e:exp (n:ℝ) ≤ (3:ℝ)^n:=by
    rw [show (n:ℝ)=(n:ℝ)*1 by ring,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [Real.exp_one_lt_d9]) _
  simpa only [mul_pow,mul_comm] using a.trans (mul_le_mul_of_nonneg_left (b.trans e) (pow_nonneg up.le n))

lemma upperScale (n:ℕ){c ε S:ℝ}(n5:5≤(n:ℝ))(nc:(n:ℝ)≤c)(ep:0<ε)
    (precision:(n:ℝ)^2*ε<1)(sval:S=log (1/((n:ℝ)*ε))/12)
    (warm:64*((n:ℝ)+log (1024*c))≤S):
    1+(commonCap n c ε:ℝ) ≤ 128*n*c*((2^25:ℝ)*(c/n)*(S/n))^n:=by
  let K:=⌈log (16*c*max (n:ℝ) (1/ε))/log 2⌉₊
  let J:=⌈2700*c⌉₊
  have np:0<(n:ℝ):=by linarith only [n5]
  have cp:0<c:=np.trans_le nc
  have c1:1≤c:=by linarith only [nc,n5]
  have lc:=log_nonneg c1
  have lcS:=log_le_log cp (show c≤1024*c by linarith only [cp])
  have sn:(n:ℝ) ≤ S:=by linarith only [warm,lcS,lc,n5]
  have sm:(n:ℝ)≤1/ε:=by
    rw [le_div_iff₀ ep]
    nlinarith only [precision,mul_le_mul_of_nonneg_right (show (n:ℝ)≤(n:ℝ)^2 by nlinarith only [n5,sq_nonneg ((n:ℝ)-1)]) ep.le]
  have z:log (16*c*max (n:ℝ) (1/ε))=4*log 2+log c+log n+12*S:=by
    rw [sval,max_eq_right sm,one_div,one_div,log_mul (by positivity) (inv_ne_zero ep.ne'),log_mul (by norm_num) cp.ne',
      log_inv,log_inv,log_mul np.ne' ep.ne',show log 16=4*log 2 by rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num];ring
  have nl:=log_nonneg (show 1≤(n:ℝ) by linarith only [n5])
  have ss:0≤S:=np.le.trans sn
  have lb:0≤log (16*c*max (n:ℝ) (1/ε))/log 2:=by rw [z];positivity
  have kh:(K:ℝ)≤100*S:=by
    apply (Nat.ceil_lt_add_one lb).le.trans
    suffices h:log (16*c*max (n:ℝ) (1/ε))/log 2 ≤ 100*S-1 by linarith only [h]
    rw [div_le_iff₀ (log_pos (by norm_num)),z]
    nlinarith only [warm,lcS,lc,log_le_sub_one_of_pos np,sn,n5,log_two_lt_d9,mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0≤100*S by positivity)]
  have jh:(J:ℝ)≤3000*c:=by
    have a:=Nat.ceil_lt_add_one (show 0≤2700*c by positivity);dsimp only [J];linarith only [a,c1]
  have NN:0<n:=by exact_mod_cast np
  let A:ℝ:=(n+K).choose n
  let B:ℝ:=(n+J).choose n
  have aa:1≤A:=by dsimp only [A];exact_mod_cast Nat.choose_pos (Nat.le_add_right n K)
  have bb:1≤B:=by dsimp only [B];exact_mod_cast Nat.choose_pos (Nat.le_add_right n J)
  have ab:=one_le_mul_of_one_le_of_one_le aa bb
  have nc1:1≤(n:ℝ)*c:=one_le_mul_of_one_le_of_one_le (by linarith only [n5]) c1
  have cap:1+(commonCap n c ε:ℝ) ≤ 128*n*c*(A*B):=by
    dsimp only [commonCap];push_cast
    change 1+(↑⌈16*(n:ℝ)*c⌉₊+1+A*B)≤_
    have h:=Nat.ceil_lt_add_one (show 0≤16*(n:ℝ)*c by positivity)
    nlinarith only [h,ab,nc1,mul_nonneg (sub_nonneg.mpr nc1) (sub_nonneg.mpr ab)]
  apply cap.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have h:=mul_le_mul (countUpper (k:=K) NN) (countUpper (k:=J) NN) (zero_le_one.trans bb) (by positivity)
  rw [←mul_pow] at h
  apply h.trans
  apply pow_le_pow_left₀ (by positivity)
  have hK:1+(K:ℝ)/n≤101*(S/n):=by field_simp [np.ne'];nlinarith only [sn,kh]
  have hJ:1+(J:ℝ)/n≤3001*(c/n):=by field_simp [np.ne'];nlinarith only [nc,jh]
  have w:=mul_le_mul hK hJ (by positivity) (by positivity)
  nlinarith only [w,mul_nonneg (div_nonneg ss np.le) (div_nonneg cp.le np.le)]
end LongTails.Proofs.SeparableLogisticSparseCycle

open Real LongTails.Proofs.SeparableLogisticDimer LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison (box)
namespace LongTails.Proofs.SeparableLogisticSparseCycle

lemma ratio (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(precision:(p.n:ℝ)^2*p.ε<1):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let h:=helpers n c
    let r:=n-3*h
    let S:=log (1/((n:ℝ)*p.ε))/12
    let L:=1+log (32*c/(c-r))
    (n:ℝ)≤c → 2≤r → 2^20*(n:ℝ)*c*((2^29*(c/n))*L)^n≤S →
    (1+(OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))/(1+(profile n c p.ε:ℝ))≤ S^(3*h+2):=by
  intro n c h r S L nlc rr cash
  let d:=r-1
  let M:=max (n:ℝ) c
  let t:=⌊(S-log (1024*M^2))/(4*L)⌋₊
  let y:=S/(16*L*n)
  let G:ℝ:=2^29*(c/n)*L
  have nr:5≤(n:ℝ):=by exact_mod_cast n5
  have np:0<(n:ℝ):=by linarith only [nr]
  obtain ⟨_,slack,_⟩:=helperCost (c:=c) (n:=n) p.n.pos rr
  have cp:0<c:=np.trans_le nlc
  have c1:1≤c:=by linarith only [nlc,nr]
  have gap:0<c-(r:ℝ):=by linarith only [slack]
  have r0:0≤(r:ℝ):=Nat.cast_nonneg _
  have F1:1≤32*c/(c-r):=(one_le_div gap).mpr (by linarith only [cp,r0])
  have L1:1≤L:=by dsimp only [L];linarith only [log_nonneg F1]
  have lp:0<L:=zero_lt_one.trans_le L1
  have cn:1≤c/n:=(one_le_div np).mpr nlc
  have lg:L≤G:=by dsimp only [G];nlinarith only [mul_le_mul_of_nonneg_right cn lp.le,lp]
  have g1:1≤G:=L1.trans lg
  have gn:1≤G^n:=one_le_pow₀ g1
  have money:2^20*(n:ℝ)*c≤S:=(le_mul_of_one_le_right (by positivity) gn).trans cash
  have gL:L≤G^n:=lg.trans (by simpa only [pow_one] using pow_le_pow_right₀ g1 (show 1≤n by omega))
  have nL:64*(n:ℝ)*L≤S:=by
    apply le_trans _ cash
    exact mul_le_mul (by nlinarith only [mul_le_mul_of_nonneg_left c1 np.le,np]:64*(n:ℝ)≤2^20*(n:ℝ)*c) gL lp.le (by positivity)
  have lc0:0 ≤ log (1024*c):=log_nonneg (by linarith only [c1])
  have lc:=log_le_sub_one_of_pos (show 0<1024*c by positivity)
  have warm:64*((n:ℝ)+log (1024*c))≤S:=by
    nlinarith only [money,lc,mul_le_mul_of_nonneg_right nr cp.le,mul_le_mul_of_nonneg_left c1 np.le]
  have ss:1≤S:=by linarith only [warm,nr,lc0]
  have mlog:2*log (1024*M^2) ≤ S:=by
    dsimp only [M];rw [max_eq_right nlc,log_mul (by norm_num) (by positivity),log_pow];push_cast
    nlinarith only [money,log_le_sub_one_of_pos cp,log_le_sub_one_of_pos (by norm_num:0<(1024:ℝ)),mul_le_mul_of_nonneg_right nr cp.le,slack,r0]
  have tt:=Nat.lt_floor_add_one ((S-log (1024*M^2))/(4*L))
  change _ < (t:ℝ)+1 at tt
  have tt':=(div_lt_iff₀ (by positivity)).mp tt
  have ts:S/(16*L) ≤ t:=by
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [tt',mlog,nL,mul_le_mul_of_nonneg_right nr lp.le,lp]
  have tn:n≤t:=by
    exact_mod_cast ((le_div_iff₀ (show 0<16*L by positivity)).mpr (by nlinarith only [nL,mul_nonneg np.le lp.le]):(n:ℝ)≤S/(16*L)).trans ts
  have dt:d≤t:=by dsimp only [d,r];omega
  have tp:0<t:=by omega
  have F: profile n c p.ε=(t+d).choose d:=by
    dsimp only [profile];rw [ite_eq_left (show 2≤r ∧ 0<t from ⟨rr,tp⟩),min_eq_left dt]
  have yp:0≤y:=by dsimp only [y];exact div_nonneg (zero_le_one.trans ss) (by positivity)
  have ys:y≤S:=by dsimp only [y];apply div_le_self (zero_le_one.trans ss);nlinarith only [mul_le_mul_of_nonneg_left nr lp.le,L1]
  have dn:d≤n:=by dsimp only [d,r];omega
  have side:y*(d:ℝ)≤t:=by
    have a:=mul_le_mul_of_nonneg_left (show (d:ℝ)≤n by exact_mod_cast dn) yp
    have b:y*(n:ℝ)=S/(16*L):=by dsimp only [y];field_simp
    linarith only [a,b,ts]
  have D:y^d≤(profile n c p.ε:ℝ):=by rw [F];exact box yp side
  have deg:n=d+(3*h+1):=by dsimp only [r] at rr;dsimp only [d,r];omega
  have yN:y^n ≤ (profile n c p.ε:ℝ)*S^(3*h+1):=by
    conv_lhs => rw [deg,pow_add]
    exact mul_le_mul D (pow_le_pow_left₀ yp ys _) (pow_nonneg yp _) (Nat.cast_nonneg _)
  have U:=upperScale n nr nlc ep precision (show S=log (1/((n:ℝ)*p.ε))/12 from rfl) warm
  have base:(2^25:ℝ)*(c/n)*(S/n)=G*y:=by dsimp only [G,y];field_simp;ring
  rw [base,mul_pow,←mul_assoc] at U
  have head:128*(n:ℝ)*c*G^n≤S:=by
    apply le_trans _ cash;apply mul_le_mul_of_nonneg_right _ (by positivity);nlinarith only [mul_nonneg np.le cp.le]
  have cap:(OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤(commonCap n c p.ε:ℝ):=by exact_mod_cast upperCap p
  have u:=U.trans (mul_le_mul head yN (pow_nonneg yp _) (zero_le_one.trans ss))
  apply (div_le_iff₀ (by positivity)).mpr
  have z:S*((profile n c p.ε:ℝ)*S^(3*h+1))=(profile n c p.ε:ℝ)*S^(3*h+2):=by rw [show 3*h+2=(3*h+1)+1 by omega,pow_succ];ring
  rw [z] at u
  nlinarith only [cap,u,pow_nonneg (zero_le_one.trans ss) (3*h+2)]
end LongTails.Proofs.SeparableLogisticSparseCycle

namespace LongTails.Proofs.SeparableLogisticSparseCycle

set_option maxRecDepth 8192 in
lemma publicFloor (p:Params):profile p.n ((p.R/p.γ)^2) p.ε ≤ OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  unfold OracleTemplate.SeparableLogisticLossGDLowerBound.budget
  dsimp only
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_left ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  apply le_trans _ (le_max_right ..)
  exact le_max_left ..

lemma queryRatio (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(precision:(p.n:ℝ)^2*p.ε<1):
    let n:ℕ:=p.n
    let c:=(p.R/p.γ)^2
    let h:=helpers n c
    let r:=n-3*h
    let S:=log (1/((n:ℝ)*p.ε))/12
    let L:=1+log (32*c/(c-r))
    (n:ℝ)≤c → 2≤r → 2^20*(n:ℝ)*c*((2^29*(c/n))*L)^n≤S →
    (1+(OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1):ℝ))/(1+(OracleTemplate.SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):ℝ))≤ S^(3*h+2):=by
  intro n c h r S L nc hr warm
  apply le_trans _ (ratio p n5 ep precision nc hr warm)
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact add_le_add_right (Nat.cast_le.mpr (publicFloor p)) 1

end LongTails.Proofs.SeparableLogisticSparseCycle
