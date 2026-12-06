import LongTails.Proofs.SeparableLogisticFiniteFace.LowerPrice
import LongTails.Proofs.SeparableLogisticDimer.PairBudget
import LongTails.Proofs.SeparableLogisticDimer.PairUpper

open Real LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticDimer
namespace LongTails.Proofs.SeparableLogisticFiniteFace

lemma actual (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n5:5≤(p.n:ℕ))(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=2+n^2/((n-2)^2-2)
    let z:=log (128/min 1 (c-C))
    let S:=log (1/(n*p.ε))/12
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    16/5≤c → c≤6 → C<c → log n<S → S/z≤128*(1+D):=by
  intro n c C z S D cm cu fit high
  let k:=(p.n:ℕ)-2
  have k3:3≤k:=by dsimp only [k];omega
  have sub:(k:ℝ)=n-2:=by dsimp only [k,n];rw [Nat.cast_sub (by omega)];norm_num
  have id:2+((k:ℝ)+2)^2/((k:ℝ)^2-2)=C:=by dsimp only [C];rw [sub];ring
  have raw:=transferPrice p rp gp ep k3 (id ▸ fit) cu
  change S/log (128/min 1 (c-(2+((k:ℝ)+2)^2/((k:ℝ)^2-2))))≤_ at raw
  rw [id] at raw
  have low:=Pair.accessible p n5 rp gp ep cm (by linarith only [cu]) prec high
  have low':(LongTails.Proofs.SeparableLogisticRepeatedBudget.term p 2 k:ℝ)≤D:=Nat.cast_le.mpr low
  linarith only [low',raw]

lemma windowPrice (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n5:5≤(p.n:ℕ))(n24:(p.n:ℕ)≤24)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=2+n^2/((n-2)^2-2)
    let X:=n+log (2/p.ε)/log (4/max p.ε (c-C))
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    16/5≤c → c≤6 → c-C≤1 → X≤8192*(1+D):=by
  intro n c C X D cm cu small
  let S:=log (1/(n*p.ε))/12
  have d0:0≤D:=Nat.cast_nonneg _
  have nlo:5≤n:=by dsimp only [n];exact_mod_cast n5
  have nhi:n≤24:=by dsimp only [n];exact_mod_cast n24
  have np:0<n:=by linarith only [nlo]
  have e1:p.ε≤1:=by
    change n^2*p.ε<1 at prec
    nlinarith only [prec,mul_le_mul_of_nonneg_right (show 1≤n^2 by nlinarith only [sq_nonneg (n-1),nlo]) ep.le]
  by_cases ee:c-C≤p.ε
  · dsimp only [X];rw [max_eq_left ee]
    have pos:=log_pos ((one_lt_div ep).mpr (by linarith only [e1]:p.ε<4))
    have le:=log_le_log (div_pos (by norm_num:0<(2:ℝ)) ep) (div_le_div_of_nonneg_right (by norm_num: (2:ℝ)≤4) ep.le)
    have b:log (2/p.ε)/log (4/p.ε)≤1:=(div_le_one pos).mpr le
    linarith only [b,nhi,d0]
  · have q0:=ep.trans (lt_of_not_ge ee)
    let q:=c-C
    let h:=log (4/q)
    let z:=log (128/q)
    have q1:q≤1:=small
    have hp:1≤h:=by
      apply (le_log_iff_exp_le (by positivity)).mpr
      apply (le_div_iff₀ q0).mpr
      nlinarith only [mul_le_mul_of_nonneg_left q1 (exp_pos 1).le,exp_one_lt_d9]
    have hh:=zero_lt_one.trans_le hp
    have zextra:z=5*log 2+h:=by
      dsimp only [h,z]
      rw [show (128:ℝ)/q=2^5*(4/q) by ring,log_mul (by norm_num) (by positivity),log_pow];norm_num
    have zz:z≤5*h:=by linarith only [zextra,log_two_lt_d9,hp]
    have zp:0<z:=by linarith only [zextra,hp,log_two_gt_d9]
    have l:log (2/p.ε)=12*S+log (2*n):=by
      dsimp only [S]
      rw [log_div (by norm_num) ep.ne',one_div,log_inv,log_mul np.ne' ep.ne',log_mul (by norm_num) np.ne'];ring
    have ln:log (2*n)≤48:=by linarith only [log_le_sub_one_of_pos (show 0<2*n by positivity),nhi]
    change n+log (2/p.ε)/log (4/max p.ε q)≤_
    rw [max_eq_right (le_of_not_ge ee)]
    change n+log (2/p.ε)/h≤_
    suffices bound:S≤640*(1+D)*h by
      have v:log (2/p.ε)/h≤7680*(1+D)+48:=(div_le_iff₀ hh).mpr (by nlinarith only [l,ln,bound,hp])
      linarith only [v,d0,nhi]
    by_cases high:log n<S
    · have pay:=actual p rp gp ep n5 prec cm cu (by linarith only [q0]:C<c) high
      change S/log (128/min 1 q)≤128*(1+D) at pay
      rw [min_eq_right q1] at pay
      have size: S≤128*(1+D)*z:=(div_le_iff₀ zp).mp pay
      nlinarith only [size,mul_le_mul_of_nonneg_left zz (show 0≤1+D by linarith only [d0])]
    · have h1:=mul_nonneg d0 hh.le
      linarith only [le_of_not_gt high,log_le_sub_one_of_pos np,nhi,hp,h1]

lemma supercritical (p:Params)(rp:0<p.R)(gp:0<p.γ)(ep:0<p.ε)(n5:5≤(p.n:ℕ))(n24:(p.n:ℕ)≤24)(prec:(p.n:ℝ)^2*p.ε<1):
    let n:ℝ:=p.n
    let c:=(p.R/p.γ)^2
    let C:=2+n^2/((n-2)^2-2)
    let D:ℝ:=SeparableLogisticLossGDLowerBound.budget p (0:Fin 1)
    let U:ℝ:=SeparableLogisticLossGD.budget p (0:Fin 1)
    16/5≤c → c≤6 → 1/10^15≤c-C → log (1+U)≤10000*log (1+D):=by
  intro n c C D U cm cu warm
  let S:=log (1/(n*p.ε))/12
  let q:=min 1 (c-C)
  let z:=log (128/q)
  have nr:5≤n:=by dsimp only [n];exact_mod_cast n5
  have nc:n≤24:=by dsimp only [n];exact_mod_cast n24
  have np:0<n:=by linarith only [nr]
  have qq:1/10^15≤q:=le_min (by norm_num) warm
  have qp:0<q:=lt_of_lt_of_le (by norm_num) qq
  have q1:q≤1:=min_le_left ..
  have zz:0<z:=log_pos ((one_lt_div qp).mpr (by linarith only [q1]))
  have zcap:z≤60:=by
    have ratio:128/q≤2^60:=by apply (div_le_iff₀ qp).mpr;norm_num at qq ⊢;linarith only [qq]
    have lg:=log_le_log (by positivity:0<128/q) ratio
    rw [log_pow] at lg;norm_num only [Nat.cast_ofNat] at lg
    linarith only [lg,log_two_lt_d9]
  have d1:1≤D:=by dsimp only [D];exact_mod_cast Sample.floorOne p n5 ep prec (by linarith only [cm])
  have cap:S≤8192*(1+D):=by
    by_cases high:log n<S
    · have k:=actual p rp gp ep n5 prec cm cu (by linarith only [warm]:C<c) high
      have b:S≤128*(1+D)*z:=(div_le_iff₀ zz).mp k
      nlinarith only [b,mul_le_mul_of_nonneg_left zcap (by linarith only [d1]:0≤1+D),d1]
    · linarith only [le_of_not_gt high,log_le_sub_one_of_pos np,nc,d1]
  have np2: n*p.ε≤1:=by
    change n^2*p.ε<1 at prec
    nlinarith only [prec,mul_le_mul_of_nonneg_right (show n≤n^2 by nlinarith only [nr,sq_nonneg (n-1)]) ep.le]
  have s0:0≤S:=div_nonneg (log_nonneg ((one_le_div (by positivity)).mpr np2)) (by norm_num)
  have ln:=log_le_log (by linarith only [s0]:0<1+S) (by linarith only [cap,d1]:1+S≤2^14*(1+D))
  rw [log_mul (by norm_num) (by linarith only [d1]),log_pow] at ln
  norm_num only [Nat.cast_ofNat] at ln
  have raw:=Pair.upperPrice p n5 ep prec (by linarith only [cm]) (by linarith only [cu])
  change log (1+U)≤1000+log n+c*log (1+S) at raw
  have lg:=log_le_log (by norm_num:0<(2:ℝ)) (by linarith only [d1]:2≤1+D)
  nlinarith only [raw,ln,mul_le_mul_of_nonneg_right cu (log_nonneg (by linarith only [s0]:1≤1+S)),log_le_sub_one_of_pos np,nc,lg,log_two_gt_d9,log_two_lt_d9]

end LongTails.Proofs.SeparableLogisticFiniteFace
