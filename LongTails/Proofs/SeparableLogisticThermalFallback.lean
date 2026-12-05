import LongTails.Proofs.SeparableLogisticPaddedProfile
import LongTails.Proofs.SeparableLogisticThermalScale

namespace LongTails.Proofs.SeparableLogisticThermalFallback

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma hard {p:Params} (I:Instance p) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (hn:4≤(p.n:ℕ))
    {c H η:ℝ} (room:c≤(p.R/p.γ)^2) (scale:p.ε*H^2=1) (hh:0<H)
    (shallow:log H≤10^11*exp (2*10^31)) (lo:H≤c) (hi:c≤H^3) (hp:0<η)
    (T:ℕ) (tp:0<T) (cost:(T:ℝ)≤c*H/exp (10^34)):
    ∃ D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[T] 0):=by
  let v:=(p.R/p.γ)^2
  let L:=log (1/p.ε)
  let X:=sqrt (c*H)/L
  let U:=SeparableLogisticPaddedProfile.size v p.ε H L
  have cp:=hh.trans_le lo
  obtain ⟨hb,_,_,_⟩:=SeparableLogisticThermalScale.paid hh cp hi tp cost
  have inv:1/p.ε=H^2:=(div_eq_iff ep.ne').mpr (by linarith only [scale])
  have h:H=1/sqrt p.ε:=by
    have e:0<1/sqrt p.ε:=one_div_pos.mpr (sqrt_pos.mpr ep)
    apply (sq_eq_sq₀ hh.le e.le).mp
    rw [div_pow,one_pow,sq_sqrt ep.le,inv]
  have ln:L=2*log H:=by dsimp only [L];rw [inv,log_pow,Nat.cast_ofNat]
  have h1:1≤log H:=(le_log_iff_exp_le hh).mpr (by linarith only [exp_one_lt_three,hb])
  have lp:1≤L:=by linarith only [ln,h1]
  have l0:=zero_lt_one.trans_le lp
  have eu:p.ε<log 2:=by
    have b:=mul_self_le_mul_self (by norm_num:(0:ℝ)≤4) (show 4≤H by linarith only [hb])
    nlinarith only [scale,mul_le_mul_of_nonneg_left b ep.le,log_two_gt_d9]
  have sq:=sq_sqrt (mul_nonneg cp.le hh.le)
  have sn:=sqrt_nonneg (c*H)
  have xr:X≤sqrt (c*H):=div_le_self sn lp
  have xc:sqrt (c*H)≤c:=(sq_le_sq₀ sn cp.le).mp (by nlinarith only [sq,mul_le_mul_of_nonneg_left lo cp.le])
  have xh:sqrt (c*H)≤H^2:=(sq_le_sq₀ sn (sq_nonneg H)).mp (by nlinarith only [sq,mul_le_mul_of_nonneg_right hi hh.le])
  have xu:X≤U:=by
    apply le_min (le_min ((xr.trans xc).trans room) ((xr.trans xh).trans_eq inv.symm))
    exact le_min (xr.trans (sqrt_le_sqrt (mul_le_mul_of_nonneg_right room hh.le)))
      ((div_le_div_of_nonneg_right (xc.trans room) l0.le).trans (le_max_right ..))
  have xp:0≤X:=div_nonneg sn l0.le
  have lcap:L≤exp (3*10^31):=by
    rw [show (3*(10:ℝ)^31)=10^31+2*10^31 by ring,exp_add]
    have m:2*10^11≤exp ((10:ℝ)^31):=by linarith only [add_one_le_exp ((10:ℝ)^31)]
    nlinarith only [ln,shallow,mul_le_mul_of_nonneg_right m (exp_pos (2*(10:ℝ)^31)).le]
  have f:L^2*exp 38200≤exp (10^34):=by
    calc
      _ ≤ (exp (3*10^31))^2*exp 38200 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ l0.le lcap 2) (exp_pos _).le
      _ = exp ((3*10^31)+(3*10^31)+38200) := by rw [pow_two,←exp_add,←exp_add]
      _ ≤ _ := exp_le_exp.mpr (by norm_num)
  have sub:c*H/exp (10^34)≤X^2/exp 38200:=by
    dsimp only [X];rw [div_pow,sq,div_div]
    exact div_le_div_of_nonneg_left (mul_nonneg cp.le hh.le) (by positivity) f
  have cap:(T:ℝ)≤U^2/exp 38200:=(cost.trans sub).trans (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ xp xu 2) (exp_pos _).le)
  apply SeparableLogisticPaddedProfile.hard I rp gp ep eu hn hp T
  change T≤⌊(SeparableLogisticPaddedProfile.size v p.ε (1/sqrt p.ε) L)^2/exp 38200⌋₊
  rw [←h];exact (Nat.le_floor_iff (by positivity)).mpr cap

end LongTails.Proofs.SeparableLogisticThermalFallback
