import LongTails.Proofs.SeparableLogisticRepeatedRank.HelperGeometry
open Real LongTails.Setups.SeparableLogisticLossGD
namespace LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper
lemma transfer (p:Params)(ep:0<p.ε)(n5:5≤(p.n:ℕ)):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let r:=(p.n:ℕ)-1
    let q:=1-critical n/c
    let P:=log (1/(2*n*p.ε))/100-log (65536*c^2/q)
    critical n<c →
    (⌊P/(4*n*log (2*n/q))⌋₊-1)^((p.n:ℕ)-2)≤LongTails.Proofs.SeparableLogisticHotBudget.term p r 1:=by
  intro n c r q P enough
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have rdef:(r:ℝ)=n-1:=by dsimp only [r,n];rw [Nat.cast_sub (by omega)];norm_num
  have rp:0<(r:ℝ):=by linarith only [rdef,nr]
  let J:=⌈sqrt (1+(r:ℝ))/2⌉₊
  let u:=2*(J:ℝ)+1
  let C:=(r:ℝ)+(u-2)*(u+(r:ℝ))^2/(2*r)
  let s:=(1+C/c)/2
  have g:=oneHelper nr rdef
  change 2≤u ∧ u^2≤9*n ∧ 0≤C ∧ C≤50*n*sqrt n at g
  obtain ⟨u2,u9,C0,CC⟩:=g
  have id:C=critical n:=by
    dsimp only [C,u,J,critical]
    rw [rdef,show 1+(n-1)=n by ring]
  have cf:C<c:=id ▸ enough
  have cn:n≤C:=id ▸ (thresholdSize nr).1
  have nc:=cn.trans cf.le
  have cp:=np.trans_le nc
  have q0:0<q:=by dsimp only [q];rw [←id];linarith only [(div_lt_one cp).mpr cf]
  have q1:q≤1:=by dsimp only [q];rw [←id];linarith only [div_nonneg C0 cp.le]
  have gap:1-s=q/2:=by dsimp only [s,q];rw [id];ring
  have posg:0<1-s:=by rw [gap];positivity
  let Q:ℝ:=(1/(2*n*p.ε))^(1/100:ℝ)
  let den:=1024*max (c/(r:ℝ)) (n*u^2/(1-s))
  let V:=Q/den
  have den0:0<den:=by dsimp only [den];apply mul_pos (by norm_num);exact (div_pos cp rp).trans_le (le_max_left ..)
  have qp:0<Q:=rpow_pos_of_pos (by positivity) _
  have vp:=div_pos qp den0
  have qsq:=pow_le_pow_left₀ np.le nc 2
  have bound:den≤65536*c^2/q:=by
    have h:n*u^2/(1-s)≤18*c^2/q:=by
      rw [gap,show n*u^2/(q/2)=2*(n*u^2)/q by ring]
      apply div_le_div_of_nonneg_right _ q0.le
      nlinarith only [mul_le_mul_of_nonneg_left u9 np.le,qsq]
    have c1:c≤c^2:=by nlinarith only [nc,nr,sq_nonneg (c-1)]
    have v:=div_le_self cp.le (show 1≤(r:ℝ) by linarith only [rdef,nr])
    have l:c^2≤18*c^2/q:=by
      apply (le_div_iff₀ q0).mpr
      nlinarith only [mul_le_mul_of_nonneg_left q1 (sq_nonneg c),sq_nonneg c]
    have z:max (c/(r:ℝ)) (n*u^2/(1-s))≤18*c^2/q:=max_le (v.trans (c1.trans l)) h
    dsimp only [den];simp only [mul_div_assoc] at z ⊢
    nlinarith only [z,div_nonneg (sq_nonneg c) q0.le]
  have lg:=log_le_log den0 bound
  have lq:log Q=log (1/(2*n*p.ε))/100:=by dsimp only [Q];rw [log_rpow (by positivity)];ring
  have lv:P≤log V:=by dsimp only [P,V];rw [log_div qp.ne' den0.ne',lq];linarith only [lg]
  let d:=r-1
  have dp:0<(d:ℝ):=by dsimp only [d,r];exact_mod_cast (show 0<(p.n:ℕ)-1-1 by omega)
  have de:(d:ℝ)=(r:ℝ)-1:=by dsimp only [d];rw [Nat.cast_sub (show 1≤r by dsimp only [r];omega)];norm_num
  have eq:(p.n:ℕ)-2=d:=by dsimp only [d,r];omega
  let t:=((r:ℝ)-1)/(1-s)
  have th:1<t:=by
    dsimp only [t];apply (one_lt_div posg).mpr
    linarith only [rdef,gap,q1,nr]
  have tc:t≤2*n/q:=by
    dsimp only [t];rw [gap,show ((r:ℝ)-1)/(q/2)=2*((r:ℝ)-1)/q by ring]
    apply div_le_div_of_nonneg_right _ q0.le
    linarith only [rdef]
  have tl:=log_le_log (zero_lt_one.trans th) tc
  have lt':=log_pos th
  have lg':0<log (2*n/q):=lt'.trans_le tl
  unfold LongTails.Proofs.SeparableLogisticHotBudget.term
  simp only [Nat.cast_one,one_pow,div_one,one_mul]
  rw [ite_eq_left cf,eq]
  change (⌊P/(4*n*log (2*n/q))⌋₊-1)^d≤(⌊log V/(4*(d:ℝ)*log t)⌋₊-1)^d
  by_cases zero:0≤P
  · apply Nat.pow_le_pow_left
    apply Nat.sub_le_sub_right
    apply Nat.floor_le_floor
    have price:4*(d:ℝ)*log t≤4*n*log (2*n/q):=by nlinarith only [mul_le_mul (show (d:ℝ)≤n by linarith only [de,rdef]) tl lt'.le np.le]
    exact (div_le_div_of_nonneg_left zero (by positivity) price).trans (div_le_div_of_nonneg_right lv (by positivity))
  · rw [Nat.floor_eq_zero.mpr (by apply (div_lt_one (by positivity)).mpr;linarith only [lt_of_not_ge zero,show 0<4*n*log (2*n/q) by positivity])]
    have dpos:0<d:=by exact_mod_cast dp
    simp [zero_pow (Nat.ne_of_gt dpos)]
end LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper
