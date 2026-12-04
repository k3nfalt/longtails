import LongTails.Proofs.SeparableLogisticRelay.AdjustableDyadic
import LongTails.Proofs.SeparableLogisticThreeSampleHot
namespace LogisticUniformCollision.Adjustable
open Real LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
lemma hot_threshold {B c H:ℝ} (bp:0<B) (hp:0<H) (cp:0<c) (ln:10^12≤log H) (cap:c≤H^2)
    (below:B≤exp 1000*c*log c):
    (200*(B*((10:ℝ)^40/c)))^2000≤H:=by
  let Y:=200*(B*((10:ℝ)^40/c))
  have yp:0<Y:=by dsimp only [Y];positivity
  have lp:0<log H:=by linarith only [ln]
  have lc:log c≤2*log H:=by have r:=log_le_log cp cap;simpa only [log_pow,Nat.cast_ofNat] using r
  have s:Y≤(400*(10:ℝ)^40*exp 1000)*(log H):=by
    have q:B/c≤exp 1000*log c:=(div_le_iff₀ cp).mpr (by nlinarith only [below])
    have t:=mul_le_mul_of_nonneg_left q (by norm_num:(0:ℝ)≤200*10^40)
    have u:=mul_le_mul_of_nonneg_left lc (by positivity : (0:ℝ)≤(200*10^40)*exp 1000)
    dsimp only [Y];calc
      _ = (200*10^40)*(B/c):=by ring
      _ ≤ (200*10^40)*(exp 1000*log c):=t
      _ = (200*10^40*exp 1000)*log c:=by ring
      _ ≤ (200*10^40*exp 1000)*(2*log H):=u
      _ = _:=by ring
  have small:=log_le_sub_one_of_pos (div_pos lp (by norm_num : (0:ℝ)<10^5))
  rw [log_div lp.ne' (by norm_num),log_pow] at small
  have ly:=log_le_log yp s
  rw [log_mul (by positivity) lp.ne',log_mul (by positivity) (exp_pos _).ne',log_exp,
    log_mul (x:=(400:ℝ)) (y:=(10:ℝ)^40) (by norm_num) (by norm_num),log_pow] at ly
  have log10:log (10:ℝ)≤9:=by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]
  have log4:log (400:ℝ)≤399:=by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<400)]
  apply (log_le_log_iff (pow_pos yp 2000) hp).mp
  rw [log_pow]
  norm_num only [Nat.cast_ofNat] at *;nlinarith only [ly,small,ln,log10,log4]
lemma hot_data {p:Params} (n:(p.n:ℕ)=3) {c H B g η:ℝ} (ln:10^6≤log c) (hp:0<H) (hc:H≤c) (scale:p.ε*H^2=1)
    (surface:c≤H^2/exp 100) (bp:0<B) (temp:exp 1000*c*log c≤B)
    (rp:0<p.R) (gp:0<g) (rg:p.R*g=p.γ) (norm:c*g^2=1) (step:3*B=η*p.R^2) (t:ℕ) (price:(t:ℝ)≤c*H/10^97):
    ∃ I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[t] 0):=by
  let D:ℝ:=16384;let L:=2*log c+log (log c)+1000
  have cp:0<c:=hp.trans_le hc
  have lp:0<log c:=by linarith only [ln]
  have cl:1≤log c:=by linarith only [ln]
  have ln0:=log_nonneg cl
  have ld:16384≤L:=by dsimp only [L];linarith only [ln,ln0]
  have l4:L≤4*log c:=by dsimp only [L];linarith only [log_le_sub_one_of_pos lp,ln]
  have log4:log (4:ℝ)≤3:=by linarith only [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<4)]
  have logD:log D≤14:=by
    change log (16384:ℝ)≤14
    rw [show (16384:ℝ)=2^14 by norm_num,log_pow]
    norm_num only [Nat.cast_ofNat];linarith only [log_two_lt_d9]
  have cost:2*log c+log D+log L+240+D/256≤L:=by
    have sl:=log_le_log (by linarith only [ld]:0<L) l4
    rw [log_mul (by norm_num) lp.ne'] at sl
    dsimp only [L,D];dsimp only [D] at logD;linarith only [sl,log4,logD]
  have ei:exp L=c^2*log c*exp 1000:=by
    dsimp only [L];rw [exp_add,exp_add,exp_log lp,show 2*log c=log (c^2) by rw [log_pow];norm_num,exp_log (by positivity)]
  have cutoff:SeparableLogisticThreeSampleModerate.cutoff c D L≤B:=by
    dsimp only [SeparableLogisticThreeSampleModerate.cutoff];rw [ei]
    apply (div_le_iff₀ (by dsimp only [D];positivity)).mpr
    dsimp only [D];nlinarith only [mul_le_mul_of_nonneg_right temp cp.le,mul_nonneg bp.le cp.le]
  have prec:6*c*p.ε<exp (-D/256):=by
    have ep:0<p.ε:=pos_of_mul_pos_left (scale.trans_gt zero_lt_one) (sq_nonneg H)
    have v:=mul_le_mul_of_nonneg_right ((le_div_iff₀ (exp_pos _)).mp surface) ep.le
    have delta:6<exp (100-D/256):=by dsimp only [D];linarith only [add_one_le_exp (100-(16384:ℝ)/256)]
    rw [exp_sub] at delta
    have d:6*exp (D/256)<exp 100:=(lt_div_iff₀ (exp_pos _)).mp delta
    rw [neg_div,exp_neg,inv_eq_one_div,lt_div_iff₀ (exp_pos _)]
    have v':(c*p.ε)*exp 100≤1:=by nlinarith only [v,scale]
    calc 6*c*p.ε*exp (D/256)=(c*p.ε)*(6*exp (D/256)):=by ring
         _<(c*p.ε)*exp 100:=mul_lt_mul_of_pos_left d (mul_pos cp ep)
         _≤1:=v'
  have hc9:10^9≤c:=by
    have r:=add_one_le_exp (log c/2)
    have s:10^5≤exp (log c/2):=by linarith only [r,ln]
    have t:=mul_self_le_mul_self (by norm_num : (0:ℝ)≤10^5) s
    rw [←exp_add,show log c/2+log c/2=log c by ring,exp_log cp] at t;linarith only [t]
  obtain ⟨I,w⟩:=SeparableLogisticThreeSampleHot.hot n hc9 rp gp rg norm bp step cutoff prec (by norm_num : (16384:ℝ)≤D) ld cost t
    (by dsimp only [D];nlinarith only [price,mul_le_mul_of_nonneg_left hc cp.le,sq_nonneg c])
  exact ⟨I,w t le_rfl⟩
end LogisticUniformCollision.Adjustable
