import LongTails.Proofs.SeparableLogisticDimer.SampleTransition
open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticDimer.SampleTransition
namespace LongTails.Proofs.SeparableLogisticDimer.Pair
noncomputable section

lemma upperPrice (p:Params)(n5:5≤(p.n:ℕ))(ep:0<p.ε)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let S:=log (1/(n*p.ε))/12
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    1≤c → c≤64 → log (1+U)≤1000+log n+c*log (1+S):=by
  intro n c S U cm cu
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have np:0<n:=by linarith only [nr]
  have cp:=zero_lt_one.trans_le cm
  have logn:=log_nonneg (show 1≤n by linarith only [nr])
  have logc:=log_nonneg cm
  have sl:log n≤12*S:=by
    have b:n≤1/(n*p.ε):=by
      apply (le_div_iff₀ (mul_pos np ep)).mpr
      change n^2*p.ε<1 at prec
      nlinarith only [prec]
    have h:=log_le_log np b;dsimp only [S];linarith only [h]
  have ss:0≤S:=by linarith only [sl,logn]
  have nH:n≤2*c/p.ε:=by
    apply (le_div_iff₀ ep).mpr
    change n^2*p.ε<1 at prec
    nlinarith only [cm,prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nr,sq_nonneg (n-1)]) ep.le]
  let A:=131072*max n (2*c/p.ε)*c
  let R:=max 2 (1+log A/c)
  let Z:=(exp 3*R)^c
  have r2:2≤R:=le_max_left ..
  have rp:0<R:=by linarith only [r2]
  have ap:0<A:=by dsimp only [A];positivity
  have z1:1≤Z:=one_le_rpow (one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num)) (by linarith only [r2])) cp.le
  have zp:=zero_lt_one.trans_le z1
  have zlog:log Z=c*(3+log R):=by dsimp only [Z];rw [log_rpow (by positivity),log_mul (exp_pos _).ne' rp.ne',log_exp]
  have lA:log A=18*log 2+2*log c+log n+12*S:=by
    dsimp only [A,S];rw [max_eq_right nH,log_mul (by positivity) cp.ne',log_mul (by norm_num) (by positivity),log_div (by positivity) ep.ne',log_mul (by norm_num) cp.ne',one_div,log_inv,log_mul np.ne' ep.ne',
      show log 131072=17*log 2 by rw [show (131072:ℝ)=2^17 by norm_num,log_pow];norm_num];ring
  have bound: R≤64*(1+S):=by
    apply max_le (by linarith only [ss]) _
    have lc:=log_le_log cp cu
    rw [show log 64=6*log 2 by rw [show (64:ℝ)=2^6 by norm_num,log_pow];norm_num] at lc
    have pA:0≤log A:=by linarith only [lA,logc,logn,ss,log_two_gt_d9]
    linarith only [lA,lc,sl,log_two_lt_d9,ss,div_le_self pA cm]
  have hR:=log_le_log rp bound
  rw [log_mul (by norm_num) (by linarith only [ss]),show log 64=6*log 2 by rw [show (64:ℝ)=2^6 by norm_num,log_pow];norm_num] at hR
  have sLog:=log_nonneg (show 1≤1+S by linarith only [ss])
  have product:=mul_le_mul_of_nonneg_left hR cp.le
  have constants:=mul_le_mul_of_nonneg_left log_two_lt_d9.le cp.le
  have upper:=envelope ep cm
  change U≤2^38*(1+n*c+Z) at upper
  have price:1+U≤2^48*n*Z:=by
    norm_num at upper ⊢
    nlinarith only [upper,mul_le_mul_of_nonneg_left cu np.le,mul_le_mul_of_nonneg_left z1 np.le,
      mul_le_mul_of_nonneg_right nr zp.le,nr]
  have gu:=log_le_log (by have :0≤U:=Nat.cast_nonneg _;linarith only [this]:0<1+U) price
  rw [log_mul (by positivity) zp.ne',log_mul (by norm_num) np.ne',show log (2^48)=48*log 2 by rw [log_pow];norm_num] at gu
  nlinarith only [gu,zlog,product,constants,cu,log_two_lt_d9]
end
end LongTails.Proofs.SeparableLogisticDimer.Pair
