import LongTails.Proofs.SeparableLogisticRelay.ThermalInteriorHard
import LongTails.Proofs.SeparableLogisticVariablePadding

namespace LongTails.Proofs.SeparableLogisticThermalMiddle

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma hard {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (hn:4≤(p.n:ℕ))
    {c H η:ℝ} (room:c≤(p.R/p.γ)^2) (scale:p.ε*H^2=1) (hb:10^122≤H)
    (deep:10^11*exp (2*10^31)≤log H) (lo:H≤c) (hi:c≤H^3) (hp:0<η)
    (cold:c/10^26≤η*p.R^2) (hot:η*p.R^2≤c*log H/10^35)
    (T:ℕ) (cost:(T:ℝ)≤c*H/10^45):
    ∃ I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
  let C:=c-1
  let A:=H/sqrt 2
  have root:=sq_sqrt (by norm_num : (0:ℝ)≤2)
  have sr:=sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have sr1:1≤sqrt 2:=by nlinarith only [root,sr,sq_nonneg (sqrt 2-1)]
  have sr2:sqrt 2≤2:=by nlinarith only [root,sq_nonneg (sqrt 2-1)]
  have sr3:4/3≤sqrt 2:=by by_contra! z;nlinarith only [mul_self_lt_mul_self sr.le z,root]
  have hh:0<H:=by linarith only [hb]
  have ap:0<A:=div_pos hh sr
  have cp:1≤C:=by dsimp only [C];linarith only [hb,lo]
  have cz:0<C:=zero_lt_one.trans_le cp
  have c2:c≤2*C:=by dsimp only [C];linarith only [hb,lo]
  have sl:H≤2*A:=by dsimp only [A];rw [←mul_div_assoc,le_div_iff₀ sr];nlinarith only [mul_le_mul_of_nonneg_right sr2 hh.le]
  have az:10^120≤A:=by linarith only [sl,hb]
  have ac:A≤C:=by
    dsimp only [A];apply (div_le_iff₀ sr).mpr
    have id:C=c-1:=rfl
    nlinarith only [mul_le_mul_of_nonneg_right sr3 cz.le,lo,hb,id]
  have hi':C≤A^4:=by
    have z:=pow_le_pow_left₀ hh.le sl 3
    have a0:8≤A:=by linarith only [az]
    have w:=mul_le_mul_of_nonneg_right a0 (pow_nonneg ap.le 3)
    dsimp only [C];nlinarith only [hi,z,w]
  have logH:log H≤2*log A:=by
    have sq:H≤A^2:=by nlinarith only [sl,mul_le_mul_of_nonneg_right (show 2≤A by linarith only [az]) ap.le]
    have z:=log_le_log hh sq
    rwa [log_pow,Nat.cast_ofNat] at z
  have logA:0≤log A:=log_nonneg (by linarith only [az])
  have deep':10^10*exp (2*10^31)≤log A:=by linarith only [deep,logH,exp_pos (2*10^31:ℝ)]
  have sc:(2*p.ε)*A^2=1:=by dsimp only [A];rw [div_pow,root];linarith only [scale]
  apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3<(p.n:ℕ);omega) rp gp ep C cp
    (by change c-1+1≤_;linarith only [room]) η hp T
  dsimp only
  intro I α al au
  let q:Params:=⟨3,2*p.ε,p.R/sqrt C,p.R⟩
  let B:=α*p.R^2/3
  have norm:C=(q.R/q.γ)^2:=by
    change C=(p.R/(p.R/sqrt C))^2
    rw [div_div_eq_mul_div,mul_div_cancel_left₀ _ rp.ne',sq_sqrt cz.le]
  have low:C≤10^28*B:=by
    dsimp only [B,C];nlinarith only [cold,mul_le_mul_of_nonneg_right al (sq_nonneg p.R),lo,hb]
  have high:10^34*B≤C*log A:=by
    dsimp only [B]
    nlinarith only [mul_le_mul_of_nonneg_right au (sq_nonneg p.R),hot,
      mul_le_mul_of_nonneg_left logH (hh.le.trans lo),mul_le_mul_of_nonneg_right c2 logA,mul_nonneg cz.le logA]
  obtain ⟨D,fail⟩:=LogisticUniformCollision.ShortSeed.hard (p:=q) rfl rp (div_pos rp (sqrt_pos.mpr cz))
    (mul_pos (by norm_num) ep) norm sc az deep' ac hi' low high (show 3*B=α*q.R^2 by change 3*(α*p.R^2/3)=α*p.R^2;ring)
  refine ⟨D,fail T ((Nat.le_floor_iff (by positivity)).mpr ?_)⟩
  nlinarith only [cost,mul_le_mul c2 sl hh.le (by linarith only [cz]:0≤2*C),mul_nonneg cz.le ap.le]

end LongTails.Proofs.SeparableLogisticThermalMiddle
