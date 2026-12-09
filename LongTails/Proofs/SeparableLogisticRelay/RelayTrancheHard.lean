import LongTails.Proofs.SeparableLogisticRelay.RelayCycleRepeat
import LongTails.Proofs.SeparableLogisticRelay.RelayTrancheScale
namespace LogisticUniformCollision.Param.Route
open Replay _root_.LogisticUniformCollision.Balanced Warm Set LogisticUniformRelay LongTails.Proofs LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
lemma hard {p:Params} (n:(p.n:ℕ)=3) (R:0<p.R) (gp:0<p.γ) (ep:0<p.ε) {B c H η:ℝ}
    (cg:c=(p.R/p.γ)^2) (scale:p.ε*H^2=1) (fine:2^120≤H) (temp:H≤B) (b:10^50≤B) (lg:220≤Real.log B)
    (cp:10^25*B≤c) (rate:3*B=η*p.R^2):
    ∃D:Instance p,∀t≤⌊c*H/10^12⌋₊,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  set j:=Nat.log 2 ⌊H/10^6⌋₊
  set M:=⌊c/10000⌋₊
  obtain ⟨jp,thermal,mp,round,site⟩:=pick fine temp cp
  obtain ⟨v,live⟩:=cycles b lg cp j jp thermal M mp
  let f:=F B c v
  let D:=SeparableLogisticMixedData.observations n (lift f)
  let g:=p.γ/p.R
  have gpos:0<g:=div_pos gp R
  have exactMargin:p.R*g=p.γ:=by dsimp only [g];field_simp
  have eq:c*g^2=1:=by rw [cg];dsimp only [g];field_simp
  obtain ⟨margin,radius⟩:=exact n b cp (clamp v) R gpos exactMargin eq
  have C:Control B Param.η f:=(setup b cp (clamp v)).1
  have m:0≤(lift f).m:=by change 0≤1-f.a^2;nlinarith only [mul_self_le_mul_self (by linarith only [C.coef.aa.1]:0≤f.a) C.coef.aa.2]
  have denom:0<1+100*(2:ℝ)^j:=by positivity
  change 3*(1+100*(2:ℝ)^j)<H^2 at site
  have miss:3*p.ε<1/(1+100*(2:ℝ)^j):=by
    rw [lt_div_iff₀ denom]
    nlinarith only [mul_lt_mul_of_pos_left site ep,scale]
  refine ⟨⟨D,?_⟩,?_⟩
  · exact ⟨margin,radius⟩
  · apply Physical.pulse_misses n f B η R rate m C.scale.1
    intro t le;obtain ⟨a,q⟩:=live t (le.trans round);exact ⟨a,miss.trans_le q⟩
end LogisticUniformCollision.Param.Route
