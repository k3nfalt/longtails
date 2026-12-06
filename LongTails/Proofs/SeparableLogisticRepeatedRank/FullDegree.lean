import LongTails.Proofs.SeparableLogisticRepeatedRank.HelperPrice
import LongTails.Proofs.SeparableLogisticDimer.PairBudget
import LongTails.Proofs.SeparableLogisticRepeatedRank.FiniteUpper

open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
namespace LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper

lemma fullFloor (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let q:=1-critical n/c
    let S:=log (1/(n*p.ε))/12
    let P:=(12*S-log 2)/100-log (65536*c^2/q)
    critical n<c → (⌊P/(4*n*log (2*n/q))⌋₊-1)^((p.n:ℕ)-2)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1):=by
  intro n c q S P fit
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have price:=(thresholdSize nr).1
  have nc:=price.trans fit.le
  have cp:=np.trans_le nc
  have q0:0<q:=by dsimp only [q];linarith only [(div_lt_one cp).mpr fit]
  have q1:q≤1:=by dsimp only [q];linarith only [div_nonneg (np.le.trans price) cp.le]
  have la:1≤log (2*n/q):=by
    apply (le_log_iff_exp_le (div_pos (by positivity) q0)).mpr
    apply (le_div_iff₀ q0).mpr
    nlinarith only [exp_one_lt_d9,mul_le_mul_of_nonneg_left q1 (exp_pos 1).le,nr]
  have den:0≤log (65536*c^2/q):=by
    apply log_nonneg;apply (one_le_div q0).mpr
    nlinarith only [sq_nonneg (c-1),nr,nc,q1]
  have z:log (1/(2*n*p.ε))=12*S-log 2:=by
    dsimp only [S];rw [show 1/(2*n*p.ε)=(1/(n*p.ε))/2 by ring,log_div (by positivity) (by norm_num)];ring
  by_cases enough:n≤S
  · let r:=(p.n:ℕ)-1
    have rx:2≤r:=by dsimp only [r];omega
    have rn:r<(p.n:ℕ):=by dsimp only [r];omega
    have paid:=LongTails.Proofs.SeparableLogisticDimer.Pair.ranksPaid p rx rn n5 rp gp ep (by linarith only [nc,nr]) prec (Or.inr (Or.inr enough)) (lt_of_lt_of_le (by linarith only [log_le_sub_one_of_pos np]: log n<n) enough)
    have one:(p.n:ℕ)-r=1:=by dsimp only [r];omega
    rw [one] at paid
    have l:=transfer p ep n5 fit
    change (⌊(log (1/(2*n*p.ε))/100-log (65536*c^2/q))/(4*n*log (2*n/q))⌋₊-1)^((p.n:ℕ)-2)≤_ at l
    rw [z] at l
    exact l.trans ((le_max_right ..).trans paid)
  · have pu:P≤12*n/100:=by dsimp only [P];linarith only [le_of_not_ge enough,log_two_gt_d9,den]
    have small:P/(4*n*log (2*n/q))<1:=by
      apply (div_lt_one (by positivity)).mpr
      nlinarith only [pu,mul_le_mul_of_nonneg_left la np.le,np]
    rw [Nat.floor_eq_zero.mpr small]
    simp [zero_pow (show (p.n:ℕ)-2≠0 by omega)]

lemma allRows (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(rp:0<p.R)(gp:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let q:=1-critical n/c
    let S:=log (1/(n*p.ε))/12
    let B:=n*log (2*n/q)
    let Z:=log (65536*c^2/q)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    critical n<c → 1024*(1+Z+B)≤S →
    (1+U)/(1+D)≤2^40*c*(2^17*c*B)^((p.n:ℕ)-2):=by
  intro n c q S B Z D U fit warm
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have price:=(thresholdSize nr).1
  have nc:=price.trans fit.le
  have cp:=np.trans_le nc
  have q0:0<q:=by dsimp only [q];linarith only [(div_lt_one cp).mpr fit]
  have q1:q≤1:=by dsimp only [q];linarith only [div_nonneg (np.le.trans price) cp.le]
  have la:1≤log (2*n/q):=by
    apply (le_log_iff_exp_le (div_pos (by positivity) q0)).mpr
    apply (le_div_iff₀ q0).mpr
    nlinarith only [exp_one_lt_d9,mul_le_mul_of_nonneg_left q1 (exp_pos 1).le,nr]
  have b1:n≤B:=le_mul_of_one_le_right np.le la
  have bp:=np.trans_le b1
  have lg:log c≤Z:=by
    apply log_le_log cp
    apply (le_div_iff₀ q0).mpr
    nlinarith only [nr,nc,sq_nonneg (c-1),mul_le_mul_of_nonneg_left q1 cp.le]
  have z0:0≤Z:=(log_nonneg (show 1≤c by linarith only [nr,nc])).trans lg
  let P:=(12*S-log 2)/100-Z
  let m:=⌊P/(4*B)⌋₊-1
  let d:=(p.n:ℕ)-2
  let y:=S/(128*B)
  let h:=2^17*c*B
  have dn:0≤D:=Nat.cast_nonneg _
  have dp:0<1+D:=by linarith only [dn]
  have y1:1≤y:=(one_le_div (by positivity)).mpr (by linarith only [warm,z0,bp])
  have ps:S/16≤P:=by dsimp only [P];linarith only [warm,log_two_lt_d9,bp,z0]
  have lower:=fullFloor p n5 ep rp gp prec fit
  change (⌊P/(4*n*log (2*n/q))⌋₊-1)^d≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) at lower
  rw [mul_assoc] at lower
  change m^d≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) at lower
  have lb:(m:ℝ)^d≤D:=by dsimp only [D];exact_mod_cast lower
  have ym:y≤(m:ℝ):=by
    have four:=div_le_div_of_nonneg_right ps (show 0≤4*B by positivity)
    change S/16/(4*B)≤P/(4*B) at four
    rw [show S/16/(4*B)=2*y by dsimp only [y];ring] at four
    have t:=Nat.lt_floor_add_one (P/(4*B))
    have l:⌊P/(4*B)⌋₊≤m+1:=by dsimp only [m];omega
    have ld:(⌊P/(4*B)⌋₊:ℝ)≤(m:ℝ)+1:=by exact_mod_cast l
    have y2:2≤y:=by dsimp only [y];apply (le_div_iff₀ (by positivity)).mpr;linarith only [warm,z0,bp]
    linarith only [four,y2,t,ld]
  have pow: y^d≤D:=(pow_le_pow_left₀ (zero_le_one.trans y1) ym _).trans lb
  have upper:=finitePrice p n5 ep nc (by linarith only [warm,z0,bp]:64≤S) (by linarith only [warm,z0,lg,bp]:log c≤S)
  change U≤2^40*c*(1024*c*S)^d at upper
  have eq:1024*c*S=h*y:=by dsimp only [h,y];field_simp;ring
  rw [eq,mul_pow] at upper
  have h1:1≤h:=by
    have z:=one_le_mul_of_one_le_of_one_le (show 1≤c by linarith only [nr,nc]) (show 1≤B by linarith only [nr,b1])
    dsimp only [h];norm_num;nlinarith only [z]
  have hpow:=one_le_pow₀ h1 (n:=d)
  let F:=2^40*c*h^d
  have f1:1≤F:=one_le_mul_of_one_le_of_one_le (by nlinarith only [nc,nr]:1≤2^40*c) hpow
  have uc:U≤F*D:=by
    dsimp only [F];apply upper.trans
    rw [←mul_assoc];exact mul_le_mul_of_nonneg_left pow (by positivity)
  apply (div_le_iff₀ dp).mpr
  change 1+U≤F*(1+D)
  nlinarith only [uc,f1]
end LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper
