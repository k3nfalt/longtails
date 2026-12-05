import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSchedule
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm Adjustable
lemma power_room {H c B:ℝ} (large:(10:ℝ)^200≤H) (price:H^2≤10^45*c) (heat:c≤10^28*B):
    0<H ∧ 10^200≤B ∧ 10^100*H≤c ∧ 10^90*H≤B ∧ 10^7*H*log B≤B:=by
  have hp:0<H:=by linarith only [large]
  have bh:H^2≤10^73*B:=by nlinarith only [price,heat]
  have hb:10^100*H≤c:=by nlinarith only [price,mul_le_mul_of_nonneg_right large hp.le]
  have hB:10^90*H≤B:=by nlinarith only [bh,mul_le_mul_of_nonneg_right large hp.le]
  have bbig:(10:ℝ)^200≤B:=by nlinarith only [large,hB]
  have bp:0<B:=by linarith only [bbig]
  let b:=sqrt (sqrt B)
  have sp:0<b:=Real.sqrt_pos.2 (Real.sqrt_pos.2 bp)
  have sq:b^2=sqrt B:=sq_sqrt (sqrt_nonneg B)
  have ex:b^4=B:=by calc
    _=(b^2)^2:=by ring
    _=(sqrt B)^2:=by rw [sq]
    _=B:=sq_sqrt bp.le
  have br:10^46≤b:=by
    by_contra! bad
    have u:=pow_le_pow_left₀ sp.le bad.le 4
    nlinarith only [bbig,ex,u]
  have hroot:H≤10^37*b^2:=by
    by_contra! bad
    have pos:0≤10^37*b^2:=by positivity
    have big:=mul_self_lt_mul_self pos bad
    nlinarith only [bh,ex,big,sq_nonneg (b^2)]
  have lo:log B≤4*b:=by
    rw [←ex,Real.log_pow];norm_num only [Nat.cast_ofNat];nlinarith only [Real.log_le_sub_one_of_pos sp]
  refine ⟨hp,bbig,hb,hB,?_⟩
  have cost:=mul_le_mul_of_nonneg_left lo hp.le
  have prox:=mul_le_mul_of_nonneg_right hroot sp.le
  have cube:=mul_le_mul_of_nonneg_right br (pow_nonneg sp.le 3)
  nlinarith only [cost,prox,cube,ex,pow_nonneg sp.le 3]
lemma chilling {B d h:ℝ} (bp:0<B) (hp:0<h) (dep:1/h≤d) (temp:10^7*h*log B≤B):
    exp (-(B*(d/200000)))≤1/B^4:=by
  have warm:10^7*log B≤B*d:=by
    have t:10^7*log B≤B/h:=(le_div_iff₀ hp).mpr (by nlinarith only [temp])
    nlinarith only [t,mul_le_mul_of_nonneg_left dep bp.le,show B*(1/h)=B/h by ring]
  have rhs:1/B^4=exp (-(4*log B)):=by
    rw [exp_neg,show 4*log B=log (B^4) by rw [Real.log_pow];norm_num,exp_log (by positivity)];ring
  rw [rhs];apply exp_le_exp.mpr
  by_cases l:0≤log B
  · nlinarith only [warm,l]
  · nlinarith only [l,mul_nonneg bp.le ((one_div_pos.mpr hp).le.trans dep)]
end LogisticUniformCollision.HighBox
