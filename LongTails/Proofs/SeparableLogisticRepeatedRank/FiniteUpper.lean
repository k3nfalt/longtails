import LongTails.Proofs.SeparableLogisticPairedClock.PowerUpper
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticPairedClock.PowerComparison (finiteCap)
namespace LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper
lemma finitePrice (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    n≤c → 64≤S → log c≤S →
    (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)≤2^40*c*(1024*c*S)^((p.n:ℕ)-2):=by
  intro n c S nc ss lcS
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have cp:=np.trans_le nc
  have sp:0<S:=by linarith only [ss]
  have lc:=log_nonneg (show 1≤c by linarith only [nr,nc])
  have ln:=log_nonneg (show 1≤n by linarith only [nr])
  let l:=1+log (8192*n*c^3/p.ε)
  have id:l=1+13*log 2+2*log n+3*log c+12*S:=by
    dsimp only [l,S]
    rw [log_div (by positivity) ep.ne',log_mul (by positivity:8192*n≠0) (pow_ne_zero 3 cp.ne'),
      log_mul (by norm_num:(8192:ℝ)≠0) np.ne',log_pow,one_div,log_inv,log_mul np.ne' ep.ne',
      show log 8192=13*log 2 by rw [show (8192:ℝ)=2^13 by norm_num,log_pow];norm_num]
    norm_num;ring
  have lp:0≤l:=by linarith only [id,lc,ln,ss,log_two_gt_d9]
  have lu:l≤32*S:=by linarith only [id,lcS,log_le_log np nc,log_two_lt_d9,ss]
  have log16:log (16*c)=4*log 2+log c:=by rw [log_mul (by norm_num) cp.ne',show (16:ℝ)=2^4 by norm_num,log_pow];norm_num
  have nu:n+log (16*c)≤4*c:=by linarith only [log16,log_le_sub_one_of_pos cp,nc,nr,log_two_lt_d9]
  have pos:0≤n+log (16*c):=by linarith only [nr,log16,lc,log_two_gt_d9]
  let B:=1024*c*S
  have b1:1≤c*S:=one_le_mul_of_one_le_of_one_le (by linarith only [nr,nc]) (by linarith only [ss])
  have csq:1≤c^3*S^2:=by
    have c1:1≤c:=by linarith only [nr,nc]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ c1) (one_le_pow₀ (by linarith only [ss]))
  have raw:2^20*c^2*(n+log (16*c))*l^2≤2^20*c^2*(4*c)*(32*S)^2:=by gcongr
  have head:(⌈2^20*c^2*(n+log (16*c))*l^2⌉₊:ℝ)≤2^40*c*B^2:=by
    have h:=Nat.ceil_lt_add_one (show 0≤2^20*c^2*(n+log (16*c))*l^2 by positivity)
    dsimp only [B];nlinarith only [h,raw,csq]
  have step:((1+⌈16*c*l⌉₊:ℕ):ℝ)≤B:=by
    have h:=Nat.ceil_lt_add_one (show 0≤16*c*l by positivity)
    push_cast
    dsimp only [B];nlinarith only [h,mul_le_mul_of_nonneg_left lu cp.le,b1]
  have h:=Nat.cast_le (α:=ℝ).mpr (finiteCap p (by omega))
  change _≤((⌈2^20*c^2*(n+log (16*c))*l^2⌉₊ * (1+⌈16*c*l⌉₊)^((p.n:ℕ)-4):ℕ):ℝ) at h
  push_cast only [Nat.cast_mul,Nat.cast_pow] at h
  have inc:=mul_le_mul head (pow_le_pow_left₀ (Nat.cast_nonneg _) step ((p.n:ℕ)-4)) (by positivity) (by positivity)
  apply (h.trans inc).trans_eq
  rw [mul_assoc,←pow_add,show 2+((p.n:ℕ)-4)=(p.n:ℕ)-2 by omega]
end LongTails.Proofs.SeparableLogisticRepeatedRank.OneHelper
