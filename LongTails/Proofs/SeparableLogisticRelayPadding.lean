import LongTails.Proofs.SeparableLogisticRelay.RelayCoarseTemperature
import LongTails.Proofs.SeparableLogisticVariablePadding

namespace LongTails.Proofs.SeparableLogisticRelayPadding

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution

set_option exponentiation.threshold 1024 in
lemma cold_of_room {p : Params} (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε) (hn : 4≤(p.n:ℕ))
    {c H η : ℝ} (room : c≤(p.R/p.γ)^2) (scale : p.ε*H^2=1) (fine : 2^514≤H)
    (large : 10^27*H≤c) (hp : 0<η) (temp : η*p.R^2≤c/10^26)
    (T : ℕ) (cost : (T:ℝ)≤c*H/10^15) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) := by
  let C := c-1
  let A := H/Real.sqrt 2
  have root := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have sr := Real.sqrt_pos.mpr (by norm_num : (0:ℝ)<2)
  have b1 : 1≤Real.sqrt 2 := by nlinarith only [root,sr,sq_nonneg (Real.sqrt 2-1)]
  have b2 : Real.sqrt 2≤2 := by nlinarith only [root,sq_nonneg (Real.sqrt 2-1)]
  have h4 : (4:ℝ)≤H := (by norm_num : (4:ℝ)≤2^514).trans fine
  have hh : 0<H := by linarith only [h4]
  have cp : 2≤c := by linarith only [large,h4]
  have c1 : 1≤C := by dsimp only [C]; linarith only [cp]
  have ca : c≤2*C := by dsimp only [C]; linarith only [cp]
  have ac : A≤H := div_le_self hh.le b1
  have low : H≤2*A := by
    change H≤2*(H/Real.sqrt 2)
    rw [←mul_div_assoc,le_div_iff₀ sr]
    nlinarith only [mul_le_mul_of_nonneg_right b2 hh.le]
  have fa : 2^512≤A := by
    apply (le_div_iff₀ sr).mpr
    exact (mul_le_mul_of_nonneg_left b2 (by positivity)).trans ((by norm_num : (2:ℝ)^512*2≤2^514).trans fine)
  have sq : (2*p.ε)*A^2=1 := by dsimp only [A];rw [div_pow,root];linarith only [scale]
  have eu : 2*p.ε<Real.log 2 := by
    have t := mul_self_le_mul_self (by norm_num : (0:ℝ)≤4) h4
    nlinarith only [scale,mul_le_mul_of_nonneg_left t ep.le,Real.log_two_gt_d9]
  apply SeparableLogisticVariablePadding.realize 3 (by decide) (by change 3<(p.n:ℕ);omega) rp gp ep C c1
    (by change c-1+1≤_; linarith only [room]) η hp T
  dsimp only
  intro I α al au
  let q : Params := ⟨3,2*p.ε,p.R/Real.sqrt C,p.R⟩
  let B := α*p.R^2/3
  have pos : 0<α := (half_pos hp).trans_le al
  have norm' : C=(q.R/q.γ)^2 := by
    change C=(p.R/(p.R/Real.sqrt C))^2
    rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ rp.ne',Real.sq_sqrt (zero_le_one.trans c1)]
  have top : 10^25*max B A≤C := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤10^25)]
    apply max_le
    · dsimp only [B];linarith only [mul_le_mul_of_nonneg_right au (sq_nonneg p.R),temp,ca,cp]
    · linarith only [large,ac,ca,hh]
  obtain ⟨D,miss⟩ := LogisticUniformCollision.Param.Route.below (p:=q) rfl rp
    (div_pos rp (Real.sqrt_pos.mpr (zero_lt_one.trans_le c1))) (mul_pos (by norm_num) ep) eu norm' sq fa
    (show 0<B by dsimp only [B];positivity) top (by change 3*(α*p.R^2/3)=α*p.R^2;ring)
  refine ⟨D,miss T ((Nat.le_floor_iff (by positivity [c1,fa])).mpr ?_)⟩
  have le := mul_le_mul ca low hh.le (by linarith only [c1] : 0≤2*C)
  nlinarith only [le,cost,mul_nonneg (zero_le_one.trans c1) (div_nonneg hh.le sr.le)]

set_option exponentiation.threshold 1024 in
lemma cold {p : Params} (rp : 0<p.R) (gp : 0<p.γ) (ep : 0<p.ε) (hn : 4≤(p.n:ℕ))
    {c H η : ℝ} (norm : c=(p.R/p.γ)^2) (scale : p.ε*H^2=1) (fine : 2^514≤H)
    (large : 10^27*H≤c) (hp : 0<η) (temp : η*p.R^2≤c/10^26)
    (T : ℕ) (cost : (T:ℝ)≤c*H/10^15) :
    ∃ I : Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0) :=
  cold_of_room rp gp ep hn norm.le scale fine large hp temp T cost

end LongTails.Proofs.SeparableLogisticRelayPadding
