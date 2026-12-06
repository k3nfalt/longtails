import LongTails.Proofs.SeparableLogisticDimer.SampleTransition
namespace LongTails.Proofs.SeparableLogisticDimer.Sample
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticDimer.SampleTransition
open LongTails.Algorithms.SeparableLogisticContactStep
noncomputable section

lemma upper {p:Params} (ep:0<p.ε) (cm:64≤(p.R/p.γ)^2) (nc:(p.R/p.γ)^2≤(p.n:ℝ))
    (prec:(p.n:ℝ)^2*p.ε<1) :
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let L:=log (1/(2*n*p.ε))
    log (1+(SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)) ≤
      42+2*log n + min (4*L) (c*(6+log (1+L/c))) := by
  intro n c L
  let U:= (SeparableLogisticLossGD.budget p (0:Fin 1):ℝ)
  change log (1+U)≤_
  change 64≤c at cm
  change c≤n at nc
  change n^2*p.ε<1 at prec
  have np : 0<n:=by linarith
  have cp : 0<c:=by linarith
  have ne : n*p.ε≤1:=by nlinarith only [prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [cm,nc,sq_nonneg (n-1)]) ep.le]
  have ln : 0≤log n:=log_nonneg (by linarith)
  have expL : exp L=1/(2*n*p.ε):=exp_log (by positivity)
  have reach : n/2≤exp L := by rw [expL,le_div_iff₀ (by positivity)];nlinarith only [prec]
  have lpos : 0≤L:=by apply (exp_le_exp.mp _);rw [exp_zero];linarith
  have nl : log n≤L+1:=by
    have z:=log_le_log (by positivity : 0<n/2) reach
    rw [log_div np.ne' (by norm_num),log_exp] at z;linarith only [z,log_two_lt_d9]
  have el:1≤exp L:=one_le_exp lpos
  have n2:1≤n^2:=by nlinarith only [np,cm,nc,sq_nonneg (n-1)]
  have n1:1≤n:=by linarith
  have ns:1≤n*c:=one_le_mul_of_one_le_of_one_le n1 (by linarith)
  have ncs:n*c≤n^2:=by nlinarith only [mul_le_mul_of_nonneg_left nc np.le]
  have uno:1≤1+L/c:=le_add_of_nonneg_right (div_nonneg lpos cp.le)
  have lgmono {z:ℝ} (zp:0<z) (ub:1+U≤2^40*n^2*z):log (1+U)≤40+2*log n+log z:=by
    have up : 0<1+U:=by dsimp only [U];positivity
    have q:=log_le_log up ub
    rw [log_mul (by positivity) zp.ne',log_mul (by norm_num) (sq_pos_of_pos np).ne',log_pow,log_pow] at q
    norm_num at q;linarith only [q,log_two_lt_d9]
  rw [add_min,le_min_iff]
  constructor
  · let H:=scale n c p.ε
    have hn:n≤H:= by
      unfold H scale
      apply le_mul_of_one_le_left np.le
      exact one_le_pow₀ (by norm_num)
    have x : c/(H*p.ε)≤2*c*exp L:=by
      rw [expL]
      apply (div_le_div_of_nonneg_left cp.le (mul_pos np ep) (mul_le_mul_of_nonneg_right hn ep.le)).trans_eq
      field_simp
    have ub : SeparableLogisticLossGD.budget p (0:Fin 1)≤count p:=by
      unfold SeparableLogisticLossGD.budget; rw [show (2:ℝ)^35=34359738368 by norm_num];exact (min_le_right ..).trans (min_le_left ..)
    have round:= Nat.ceil_lt_add_one (show 0≤34359738368*(1+n*c+c/(H*p.ε)) by positivity [mul_pos (np.trans_le hn) ep])
    change (count p:ℝ)<_ at round
    have w:= Nat.cast_le (α:=ℝ).mpr ub
    change U≤_ at w
    have nnc:c≤n^2:=nc.trans (by nlinarith only [n1,sq_nonneg (n-1)])
    have seg:=lgmono (exp_pos L) (by
      norm_num
      nlinarith only [w,round,x,mul_le_mul_of_nonneg_right nnc (zero_le_one.trans el),
        mul_le_mul_of_nonneg_left el (zero_le_one.trans n2),ncs,n2])
    rw [log_exp] at seg;linarith only [seg,lpos]
  · let A:=131072 * max n (2*c/p.ε)*c
    let R:=max 2 (1+log A/c)
    have small:n≤2*c/p.ε:=(le_div_iff₀ ep).mpr (by linarith)
    have leq:L= -log 2-log n-log p.ε:=by
      dsimp only [L];rw [one_div,log_inv,log_mul (by positivity) ep.ne',log_mul (by norm_num) np.ne'];ring
    have aq:log A=19*log 2+L+log n+2*log c:=by
      dsimp only [A];rw [max_eq_right small,log_mul (by positivity) cp.ne',log_mul (by norm_num) (by positivity),
        log_div (by positivity) ep.ne',log_mul (by norm_num) cp.ne',show log 131072=17*log 2 by rw [show (131072:ℝ)=2^17 by norm_num,log_pow];norm_num,leq];ring
    have rr : R≤8*(1+L/c):=by
      apply max_le (by linarith only [uno]) _
      have bd : log A≤7*c+8*L:=by linarith only [aq,nl,log_le_log cp nc,lpos,cm,log_two_lt_d9]
      have h := div_le_div_of_nonneg_right bd cp.le
      field_simp [cp.ne'] at h ⊢
      linarith only [h]
    have rr2 : 2≤R:=le_max_left ..
    have rpo:0<R:=by linarith
    let z:=(exp 3*R)^c
    have zp : 0<z:=rpow_pos_of_pos (mul_pos (exp_pos _) rpo) _
    have z1 : 1≤z:=one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) (by linarith)) cp.le
    have u:=envelope ep (by linarith : 1≤(p.R/p.γ)^2)
    change U≤2^38*(1+n*c+z) at u
    have out:=lgmono zp (by norm_num at u ⊢;nlinarith only [u,ncs,n2,z1,
      mul_le_mul_of_nonneg_left z1 (sq_nonneg n),mul_le_mul_of_nonneg_right n2 zp.le])
    have zlog:log z = c*(3+log R):=by rw [show z=(exp 3*R)^c from rfl,log_rpow (mul_pos (exp_pos _) rpo),log_mul (exp_pos _).ne' rpo.ne',log_exp]
    have h:=log_le_log rpo rr
    rw [log_mul (by norm_num) (by linarith : 1+L/c≠0),show log 8=3*log 2 by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num] at h
    have est:3+log R≤6+log (1+L/c):=by linarith only [h,log_two_lt_d9]
    linarith only [out,zlog,mul_le_mul_of_nonneg_left est cp.le]
end
end LongTails.Proofs.SeparableLogisticDimer.Sample
