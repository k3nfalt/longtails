import LongTails.Proofs.SeparableLogisticThermalScale
import LongTails.Proofs.SeparableLogisticThermalMiddle
import LongTails.Proofs.SeparableLogisticThermalCold

namespace LongTails.Proofs.SeparableLogisticThermalSteps

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

lemma hard {p:Params} (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (hn:4≤(p.n:ℕ))
    {c H η:ℝ} (room:c≤(p.R/p.γ)^2) (scale:p.ε*H^2=1) (Hpos:0<H)
    (deep:10^11*exp (2*10^31)≤log H) (lo:H≤c) (hi:c≤H^3) (hp:0<η) (T:ℕ) (tp:0<T) (cost:(T:ℝ)≤c*H/exp (10^34)):
    ∃ I:Instance p,p.ε<loss I.val ((stoppedStep I.val η)^[T] 0):=by
  have cp:=Hpos.trans_le lo
  obtain ⟨hb,fine,small,hotPrice⟩:=SeparableLogisticThermalScale.paid Hpos cp hi tp cost
  by_cases cold:η*p.R^2≤c/10^26
  · exact SeparableLogisticThermalCold.hard rp gp ep hn room scale fine lo hp cold T small
  by_cases hot:η*p.R^2≤c*log H/10^35
  · exact SeparableLogisticThermalMiddle.hard rp gp ep hn room scale hb deep lo hi hp (le_of_not_ge cold) hot T small
  let X:=sqrt (c*H)/10^36
  have xp:0<X:=div_pos (sqrt_pos.mpr (mul_pos cp Hpos)) (by norm_num)
  have sq:=sq_sqrt (mul_nonneg cp.le Hpos.le)
  have sz:=sqrt_nonneg (c*H)
  have xc:sqrt (c*H)≤c:=(sq_le_sq₀ sz cp.le).mp (by nlinarith only [sq,mul_le_mul_of_nonneg_left lo cp.le])
  have xh:sqrt (c*H)≤H^2:=(sq_le_sq₀ sz (sq_nonneg H)).mp (by nlinarith only [sq,mul_le_mul_of_nonneg_right hi Hpos.le])
  have xr:X≤sqrt (c*H):=div_le_self sz (by norm_num)
  have inv:1/p.ε=H^2:=(div_eq_iff ep.ne').mpr (by linarith only [scale])
  have l:log (1/p.ε)=2*log H:=by rw [inv,log_pow,Nat.cast_ofNat]
  have z:0≤log H:=log_nonneg (by linarith only [hb])
  have precision:p.ε<1:=by
    have h2:=mul_self_le_mul_self (by norm_num:(0:ℝ)≤2) (show 2≤H by linarith only [hb])
    nlinarith only [mul_le_mul_of_nonneg_left h2 ep.le,scale]
  apply SeparableLogisticHotPadding.hard rp gp ep precision hn xp ((xr.trans xc).trans room) ((xr.trans xh).trans_eq inv.symm) hp _ T tp hotPrice
  rw [l];dsimp only [X];nlinarith only [lt_of_not_ge hot,mul_le_mul_of_nonneg_right xc z,mul_nonneg cp.le z]

end LongTails.Proofs.SeparableLogisticThermalSteps
