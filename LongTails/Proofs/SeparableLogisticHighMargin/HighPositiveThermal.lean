import LongTails.Proofs.SeparableLogisticHighMargin.HighBoxSchedule
namespace LogisticUniformCollision.HighBox
open Real Set Replay HighWarm Adjustable
lemma power_room {H c B:ℝ} (large:(10:ℝ)^100≤H) (lo:H≤c) (heat:c*log H≤10^36*B):
    0<H ∧ 10^60≤B ∧ c≤10^36*B ∧ H≤10^36*B ∧ H*log B≤10^37*B:=by
  have hp:0<H:=by linarith only [large]
  have l1:1≤log H:=(le_log_iff_exp_le hp).mpr (by linarith only [exp_one_lt_three,large])
  have cB:c≤10^36*B:=by nlinarith only [heat,mul_le_mul_of_nonneg_left l1 (hp.le.trans lo)]
  have bbig:(10:ℝ)^60≤B:=by linarith only [large,lo,cB]
  have bp:0<B:=by linarith only [bbig]
  refine ⟨hp,bbig,cB,lo.trans cB,?_⟩
  by_cases small:B≤H^2
  · have l:=log_le_log bp small
    rw [log_pow,Nat.cast_ofNat] at l
    nlinarith only [mul_le_mul_of_nonneg_left l hp.le,mul_le_mul_of_nonneg_right lo (zero_le_one.trans l1),heat,bp]
  · have sq:=sq_sqrt bp.le
    have sp:=sqrt_pos.mpr bp
    have root:H≤sqrt B:=(le_sqrt hp.le bp.le).mpr (le_of_not_ge small)
    have l:log B≤2*sqrt B:=by
      conv_lhs => rw [←sq,log_pow]
      norm_num;linarith only [log_le_sub_one_of_pos sp]
    nlinarith only [mul_le_mul_of_nonneg_left l hp.le,mul_le_mul_of_nonneg_right root sp.le,sq,bp]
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
