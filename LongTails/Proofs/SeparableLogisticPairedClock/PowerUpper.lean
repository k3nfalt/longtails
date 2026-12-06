import LongTails.Theorems.SeparableLogisticLossGD

open LongTails.Setups.SeparableLogisticLossGD Real

namespace LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
noncomputable section

lemma finiteCap (p:Params)(n4:4≤(p.n:ℕ)): OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)≤
    LongTails.Algorithms.SeparableLogisticThreeRowRate.proposed p:=by
  unfold OracleTemplate.SeparableLogisticLossGD.budget
  dsimp only
  apply (min_le_left ..).trans
  rw [ite_eq_left n4]
  exact min_le_right ..
lemma directCap (p:Params)(ep:0<p.ε):
    let c:=(p.R/p.γ)^2
    let U:=OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
    (U:ℝ)≤2^35*(1+(p.n:ℝ)*c+c/((p.n:ℝ)*p.ε))+1:=by
  intro c U
  have top:U≤LongTails.Algorithms.SeparableLogisticContactStep.count p:=by
      unfold U OracleTemplate.SeparableLogisticLossGD.budget
      rw [show (2:ℝ)^35=34359738368 by norm_num]
      exact (min_le_right ..).trans (min_le_left ..)
  let h:=LongTails.Algorithms.SeparableLogisticContactStep.scale (p.n:ℝ) c p.ε
  have np:0<(p.n:ℝ):=by exact_mod_cast p.n.pos
  have pos:0≤c:=sq_nonneg _
  have htop:(p.n:ℝ)≤h:=by
    apply le_mul_of_one_le_left np.le
    apply one_le_pow₀ (by norm_num)
  have hp:0<h:=np.trans_le htop
  have upper:(U:ℝ)≤2^35*(1+(p.n:ℝ)*c+c/(h*p.ε))+1:=by
    apply (Nat.cast_le.mpr top).trans
    rw [show (2:ℝ)^35=34359738368 by norm_num]
    exact (Nat.ceil_lt_add_one (by positivity : 0≤34359738368*(1+(p.n:ℝ)*c+c/(h*p.ε)))).le
  have div:=div_le_div_of_nonneg_left pos (mul_pos np ep) (mul_le_mul_of_nonneg_right htop ep.le)
  linarith only [div,upper]
lemma finiteLog (p:Params)(ep:0<p.ε)(n5:5≤(p.n:ℕ)):
    let c:=(p.R/p.γ)^2
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    let U:=OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
    64≤c → (p.n:ℝ)≤c → 1024*(1+log c)≤S →
    (U:ℝ)≤(c*S)^(3*(p.n:ℕ)):=by
  intro c S U big cn money
  let n:ℝ:=p.n
  let V:=c*S
  let l:=1+log (8192*n*c^3/p.ε)
  have nlow:5≤n:=by change 5≤((p.n:ℕ):ℝ); exact_mod_cast n5
  have np:0<n:=by linarith only [nlow]
  have cp:0<c:=by linarith only [big]
  have lg:0≤log c:=log_nonneg (by linarith only [big])
  have ss:1024≤S:=by linarith only [lg,money]
  have sp:0<S:=by linarith only [ss]
  have Vlo:65536≤V:=by dsimp only [V];nlinarith only [mul_le_mul big ss (by norm_num:0≤(1024:ℝ)) cp.le]
  have vp:1≤V:=by linarith only [Vlo]
  have cV:16*c≤V:=by dsimp only [V];nlinarith only [mul_le_mul_of_nonneg_left ss cp.le,cp]
  have ns:n+log (16*c)≤V:=by
    have h:=log_le_sub_one_of_pos (mul_pos (by norm_num:0<(16:ℝ)) cp)
    dsimp only [V];nlinarith only [cn,h,mul_le_mul_of_nonneg_left ss cp.le,cp]
  have id:log (8192*n*c^3/p.ε)=log 8192+2*log n+3*log c+12*S:=by
    change _=_+12*(log (1/(n*p.ε))/12)
    rw [log_div (by positivity) ep.ne',log_mul (by positivity:8192*n≠0) (pow_ne_zero 3 cp.ne'),
      log_mul (by norm_num:(8192:ℝ)≠0) np.ne', log_pow,one_div,log_inv,log_mul np.ne' ep.ne']
    push_cast
    ring
  have lgA:log 8192≤8192:=by linarith only [log_le_sub_one_of_pos (by norm_num:0<(8192:ℝ))]
  have lV:l≤V:=by
    dsimp only [l,V];rw [id]
    nlinarith only [money,ss,lgA,log_le_log np cn,mul_le_mul_of_nonneg_right big sp.le]
  have lp:0≤l:=by
    dsimp only [l];rw [id]
    linarith only [lg,sp,log_nonneg (show 1≤n by linarith only [nlow]),log_nonneg (by norm_num:1≤(8192:ℝ))]
  have cv:c≤V:=by linarith only [cV,cp]
  have sn:0≤n+log (16*c):=add_nonneg np.le (log_nonneg (by linarith only [big]))
  have factor:(2:ℝ)^20≤V^2:=by nlinarith only [sq_nonneg (V-1024),Vlo]
  have raw:2^20*c^2*(n+log (16*c))*l^2≤V^7:=by
    calc _≤V^2*V^2*V*V^2:=by
           gcongr
         _=V^7:=by ring
  have head:((⌈2^20*c^2*(n+log (16*c))*l^2⌉₊:ℕ):ℝ)≤V^8:=by
    have f:=Nat.ceil_lt_add_one (by positivity:0≤2^20*c^2*(n+log (16*c))*l^2)
    rw [pow_succ V 7]
    nlinarith only [f,raw,mul_nonneg (show 0≤V-2 by linarith only [Vlo]) (pow_nonneg (zero_le_one.trans vp) 7),one_le_pow₀ (n:=7) vp]
  have step:((1+⌈16*c*l⌉₊:ℕ):ℝ)≤V^3:=by
    push_cast
    have f:=Nat.ceil_lt_add_one (by positivity:0≤16*c*l)
    have prod:=mul_le_mul cV lV lp (zero_le_one.trans vp)
    nlinarith only [f,prod,Vlo,sq_nonneg (V-1),mul_nonneg (sq_nonneg V) (show 0≤V-2 by linarith only [Vlo])]
  apply (Nat.cast_le.mpr (finiteCap p (by omega))).trans
  change ((⌈2^20*c^2*(n+log (16*c))*l^2⌉₊*(1+⌈16*c*l⌉₊)^((p.n:ℕ)-4):ℕ):ℝ)≤_
  push_cast only [Nat.cast_mul,Nat.cast_pow]
  apply (mul_le_mul head (pow_le_pow_left₀ (Nat.cast_nonneg _) step _) (by positivity) (by positivity)).trans
  rw [←pow_mul,←pow_add]
  apply pow_le_pow_right₀ vp
  omega

lemma directLog (p:Params)(ep:0<p.ε)(tiny:(p.n:ℝ)*p.ε≤1)(cn:(p.n:ℝ)≤(p.R/p.γ)^2):
    let c:=(p.R/p.γ)^2
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    let U:=OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
    log (1+(U:ℝ))≤40+2*log c+12*S:=by
  intro c S U
  let n:ℝ:=p.n
  have np:0<n:=by change 0<((p.n:ℕ):ℝ);exact_mod_cast p.n.pos
  have n1:1≤n:=by change 1≤((p.n:ℕ):ℝ);exact_mod_cast p.n.pos
  have c1:1≤c:=n1.trans cn
  have cp:0<c:=zero_lt_one.trans_le c1
  let A:=1/(n*p.ε)
  have ap:0<A:=by dsimp only [A];positivity
  have a1:1≤A:=(le_div_iff₀ (mul_pos np ep)).mpr (by simpa using tiny)
  have big:1≤c^2*A:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) a1
  have nca:n*c≤c^2*A:=by nlinarith only [mul_le_mul_of_nonneg_right cn cp.le,mul_le_mul_of_nonneg_left a1 (sq_nonneg c)]
  have ca:c*A≤c^2*A:=mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_left c1 cp.le]) ap.le
  have ub:=directCap p ep
  change (U:ℝ)≤2^35*(1+n*c+c/(n*p.ε))+1 at ub
  rw [show c/(n*p.ε)=c*A by dsimp only [A];ring] at ub
  have sum:1+(U:ℝ)≤2^40*(c^2*A):=by nlinarith only [ub,big,nca,ca]
  have lg:=log_le_log (show 0<1+(U:ℝ) by positivity) sum
  rw [log_mul (by norm_num) (by positivity: c^2*A≠0),log_mul (pow_ne_zero 2 cp.ne') ap.ne',log_pow,log_pow] at lg
  change log (1+(U:ℝ))≤(40:ℝ)*log 2+(2*log c+log A) at lg
  have id:12*S=log A:=by dsimp only [S,A,n];ring
  linarith only [lg,log_two_lt_d9,id]

lemma upperProfile (p:Params)(ep:0<p.ε)(tiny:(p.n:ℝ)*p.ε≤1)(n5:5≤(p.n:ℕ)):
    let c:=(p.R/p.γ)^2
    let S:=log (1/((p.n:ℝ)*p.ε))/12
    let U:=OracleTemplate.SeparableLogisticLossGD.budget p (0:Fin 1)
    64≤c → (p.n:ℝ)≤c → 1024*(1+log c)≤S →
      log (1+(U:ℝ))≤16*min S ((p.n:ℝ)*log (c*S)):=by
  intro c S U big cn money
  let n:ℝ:=p.n
  have n1:1≤n:=by change 1≤((p.n:ℕ):ℝ);exact_mod_cast p.n.pos
  have cp:0<c:=by linarith only [big]
  have lc:0≤log c:=log_nonneg (by linarith only [big])
  have ss:1024≤S:=by linarith only [money,lc]
  have sp:0<S:=by linarith only [ss]
  have qa:1≤log (c*S):=by
    rw [le_log_iff_exp_le (mul_pos cp sp)]
    apply Real.exp_one_lt_three.le.trans
    nlinarith only [mul_le_mul big ss (by norm_num:0≤(1024:ℝ)) cp.le]
  have qn:1≤n*log (c*S):=one_le_mul_of_one_le_of_one_le n1 qa
  have v1:1≤c*S:=one_le_mul_of_one_le_of_one_le (by linarith only [big]) (by linarith only [ss])
  have early:=directLog p ep tiny cn
  change log (1+(U:ℝ))≤40+2*log c+12*S at early
  have d:log (1+(U:ℝ))≤16*S:=by linarith only [early,money,ss]
  have fin:=finiteLog p ep n5 big cn money
  have upper:1+(U:ℝ)≤2*(c*S)^(3*(p.n:ℕ)):=by linarith only [fin,one_le_pow₀ (n:=3*(p.n:ℕ)) v1]
  have near:=log_le_log (by positivity:0<1+(U:ℝ)) upper
  rw [log_mul (by norm_num) (pow_ne_zero _ (mul_pos cp sp).ne'),log_pow,Nat.cast_mul] at near
  change log (1+(U:ℝ))≤log 2+3*n*log (c*S) at near
  rw [mul_min_of_nonneg _ _ (by norm_num)]
  exact le_min d (by linarith only [near,qn,log_two_lt_d9])

end
end LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison
