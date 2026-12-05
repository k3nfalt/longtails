import LongTails.Proofs.SeparableLogisticThreeSampleHot

namespace LogisticUniformCollision.VariablePrice
open Real LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution SeparableLogisticThreeSampleModerate

lemma hot {p:Params} (hn:(p.n:ℕ)=3) {c F B η g:ℝ} (cp:0<c) (big:10^9≤c) (fl:F≤log c) (fp:0<F)
    (deep:16384≤log F) (gp:0<g) (cg:c*g^2=1) (rp:0<p.R) (γ:p.R*g=p.γ) (ep:0<p.ε)
    (risk:p.ε*(c*F)^2≤1) (bp:0<B) (step:3*B=η*p.R^2) (temp:exp 1000*c*(log c)^2≤B)
    (t:ℕ) (price:(t:ℝ)≤c^2*log F/2^40):
    ∃d:Instance p,∀ j ≤ t,p.ε<loss d.val ((stoppedStep d.val η)^[j] 0):=by
  let d:=log F
  let a:=log c
  let L:=2*a+log d+log a+1000+d/256
  have f1:1≤F:=by linarith only [deep,log_le_sub_one_of_pos fp]
  have dp:0<d:=by change 16384≤d at deep;linarith only [deep]
  have le:d≤a:=by dsimp only [d,a];linarith only [fl,log_le_sub_one_of_pos fp]
  have ap:0<a:=dp.trans_le le
  have ld:0≤log d:=log_nonneg (by change 16384≤d at deep;linarith only [deep])
  have la:0≤log a:=log_nonneg (by change 16384≤d at deep;linarith only [deep,le])
  have Ld:d≤L:=by dsimp only [L];linarith only [ld,la,le,dp]
  have Lp:0<L:=dp.trans_le Ld
  have Lb:L≤5*a:=by
    dsimp only [L];change 16384≤d at deep
    linarith only [le,deep,log_le_sub_one_of_pos ap,log_le_sub_one_of_pos dp]
  have logL:log L≤log a+5:=by
    have l:=log_le_log Lp Lb
    rw [log_mul (by norm_num) ap.ne'] at l
    linarith only [l,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<5)]
  have E:exp (d/256)≤F:=(exp_le_exp.mpr (show d/256≤d by linarith only [dp])).trans_eq (exp_log fp)
  have cut:cutoff c d L≤B:=by
    apply le_trans _ temp
    dsimp only [cutoff]
    apply (div_le_iff₀ (by positivity)).mpr
    have eq:exp L=c^2*d*a*exp 1000*exp (d/256):=by
      dsimp only [L];rw [exp_add,exp_add,exp_add,exp_add,two_mul,exp_add,exp_log cp,exp_log dp,exp_log ap,pow_two]
    rw [eq]
    have g:=mul_le_mul_of_nonneg_left (E.trans fl) (show 0≤c^2*d*a*exp 1000 by positivity)
    nlinarith only [g,mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg c) dp.le) (sq_nonneg a)) (exp_pos 1000).le]
  have cf:6<c*F:=by nlinarith only [mul_le_mul_of_nonneg_left f1 cp.le,big]
  have danger:6*c*p.ε<exp (-d/256):=by
    rw [show -d/256= -(d/256) by ring,exp_neg,←one_div,lt_div_iff₀ (exp_pos _)]
    have w:=mul_lt_mul_of_pos_right cf (mul_pos (mul_pos cp fp) ep)
    have h:=mul_le_mul_of_nonneg_left E (mul_nonneg cp.le ep.le)
    nlinarith only [w,h,risk]
  exact SeparableLogisticThreeSampleHot.hot hn big rp gp γ cg bp step cut danger deep Ld
    (by change 2*a+log d+log L+240+d/256≤2*a+log d+log a+1000+d/256;linarith only [logL]) t price

end LogisticUniformCollision.VariablePrice
