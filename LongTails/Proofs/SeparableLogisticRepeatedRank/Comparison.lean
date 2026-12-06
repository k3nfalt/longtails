import LongTails.Proofs.SeparableLogisticRepeatedRank.Precision

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate Real
open LongTails.Proofs.SeparableLogisticDimer
namespace LongTails.Proofs.SeparableLogisticRepeatedRank

lemma denseLog {c S n:ℝ}(cp:0<c)(np:0<n)(size:32*c≤S)(small:S≤log n):
    (1024*S/c)^c≤n:=by
  have x:32≤S/c:=(le_div_iff₀ cp).mpr size
  have xp:0<S/c:=by linarith only [x]
  have lp:log (S/c)≤S/c/2:=by
    have z:=log_le_sub_one_of_pos (div_pos xp (by norm_num):0<S/c/2)
    rw [log_div xp.ne' (by norm_num)] at z
    linarith only [z,log_two_lt_d9]
  have h:c*(10*log 2+log (S/c))≤c*(S/c):=mul_le_mul_of_nonneg_left (by linarith only [lp,x,log_two_lt_d9]) cp.le
  have eq:c*(S/c)=S:=by field_simp
  rw [mul_div_assoc]
  apply (log_le_log_iff (rpow_pos_of_pos (mul_pos (by norm_num) xp) _) np).mp
  rw [log_rpow (mul_pos (by norm_num) xp),log_mul (by norm_num) xp.ne',show log 1024=10*log 2 by rw [show (1024:ℝ)=2^10 by norm_num,log_pow];norm_num]
  linarith only [h,eq,small]

lemma doubleBound {x y b t U:ℝ} (xx:x≤b*t)(yy:y≤b*t)(tt:1≤t)(up:U≤2^40*(x+y)):
    1+U≤(2^41*b+1)*t:=by
  nlinarith only [xx,yy,tt,up]

set_option exponentiation.threshold 100 in
lemma polylog (p:Params)(he:0<p.ε)(hr:0<p.R)(hg:0<p.γ)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    64≤c → 3*c≤n → (2^18*log c)^c≤S →
    (1+U)/(1+D)≤(2^18041+1)*S^7:=by
  intro n c S D U cm cn deep
  have cp:0<c:=by linarith only [cm]
  have np:0<n:=by linarith only [cm,cn]
  have nr:5≤n:=by linarith only [cm,cn]
  have n5:5≤(p.n:ℕ):=by dsimp only [n] at nr;exact_mod_cast nr
  have lc:1≤log c:=by apply (le_log_iff_exp_le cp).mpr;linarith only [cm,exp_one_lt_d9]
  have cost:=strongScale cm deep
  have scale:32*c≤S:=by
    have large:32≤2^18*log c:=by norm_num;linarith only [lc]
    exact (mul_le_mul_of_nonneg_right large cp.le).trans cost
  have cs:c≤S:=by linarith only [scale,cm]
  have s1:1≤S:=by linarith only [cs,cm]
  have d0:0≤D:=Nat.cast_nonneg _
  have dp:0<1+D:=by linarith only [d0]
  have pay:=Sample.productFloor he hr hg (by linarith only [cm]:3≤c) n5 prec
  have dn:(⌊n*c/2^18000⌋₊:ℝ)≤D:=by dsimp only [D];exact_mod_cast pay
  have tiny: n*c/2^18000≤1+D:=by
    have t:=Nat.lt_floor_add_one (n*c/2^18000)
    exact (t.trans_le (by linarith only [dn])).le
  have base:n*c≤2^18000*(1+D):=(div_le_iff₀' (pow_pos (by norm_num) _)).mp tiny
  have Ucap:=commonUpper p he prec cm cn cs
  change U≤2^40*(n*c+(1024*S/c)^c) at Ucap
  have S7:=one_le_pow₀ s1 (n:=7)
  have sc: (1024*S/c)^c≤(1+D)*S^7 ∨ (1024*S/c)^c≤n*c:=by
    by_cases sparse:log n<S
    · left
      have h:=(bounds p he hr hg prec cm cn cs sparse).1
      let L:=log (1/(2*n*p.ε))/100-log (1024*c^2)
      have val:L=(12*S-log 2)/100-(10*log 2+2*log c):=by
        dsimp only [L,S]
        rw [show 1/(2*n*p.ε)=(1/(n*p.ε))/2 by ring,log_div (by positivity) (by norm_num),log_mul (by norm_num) (sq_pos_of_pos cp).ne',log_pow,show log 1024=10*log 2 by rw [show (1024:ℝ)=2^10 by norm_num,log_pow];norm_num]
        norm_num;ring
      have low:((⌊L/(4*c*log c)⌋₊-1:ℕ)^(⌊c⌋₊-5):ℝ)≤D:=by
        change (⌊L/(4*c*log c)⌋₊-1)^(⌊c⌋₊-5)≤SeparableLogisticLossGDLowerBound.budget p (0:Fin 1) at h
        dsimp only [D];exact_mod_cast h
      exact (packingRatio cm d0 deep val low).2.trans (mul_le_mul_of_nonneg_right (by linarith only [d0]) (zero_le_one.trans S7))
    · right
      exact (denseLog cp np scale (le_of_not_gt sparse)).trans (le_mul_of_one_le_right np.le (by linarith only [cm]))
  let b:ℝ:=2^18000
  have b1:1≤b:=one_le_pow₀ (by norm_num) (n:=18000)
  have b0:0≤b:=zero_le_one.trans b1
  change n*c≤b*(1+D) at base
  have fee:1≤(1+D)*S^7:=one_le_mul_of_one_le_of_one_le (by linarith only [d0]) S7
  have sb:b*(1+D)≤b*((1+D)*S^7):=mul_le_mul_of_nonneg_left (le_mul_of_one_le_right dp.le S7) b0
  have inp:=base.trans sb
  have term:(1024*S/c)^c≤b*((1+D)*S^7):=by
    rcases sc with cold|hot
    · exact cold.trans (le_mul_of_one_le_left (zero_le_one.trans fee) b1)
    · exact hot.trans inp
  have finish:=doubleBound inp term fee Ucap
  apply (div_le_iff₀ dp).mpr
  rw [show (2:ℝ)^18041=2^41*b by dsimp only [b];rw [←pow_add]]
  simpa only [mul_assoc,mul_comm (1+D)] using finish
end LongTails.Proofs.SeparableLogisticRepeatedRank
