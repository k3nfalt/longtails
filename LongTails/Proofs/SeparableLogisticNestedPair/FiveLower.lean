import LongTails.Proofs.SeparableLogisticNestedPair.FiveExecution
import LongTails.Proofs.SeparableLogisticNestedPair.ModerateSteps

namespace LongTails.Proofs.SeparableLogisticNestedPair
open LongTails.Setups.SeparableLogisticLossGD
open SeparableLogisticExecution (stoppedStep)
open SeparableLogisticThreeSampleTime (epochs pairs)
open ExpandedClock (horizon)
noncomputable section

lemma fiveLower {p:Params} (hn:(p.n:ℕ)=5) (rp:0<p.R) (gp:0<p.γ)
    (ep:0<p.ε) (small:p.ε<Real.log 2) (large:(10:ℝ)^100≤(p.R/p.γ)^2)
    (acc:p.ε*((p.R/p.γ)^2)^20≤1) (η:ℝ) (rate:0<η) (T:ℕ)
    (cap:T≤⌊((p.R/p.γ)^2)^3/10^22⌋₊) :
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0) := by
  let c:=(p.R/p.γ)^2
  let g:=p.γ/p.R
  let B:=η*p.R^2/(p.n:ℝ)
  have rn:(p.n:ℝ)=5:=by exact_mod_cast hn
  have cp:0<c:=by positivity
  have bp:0<B:=by dsimp only [B];rw [rn];positivity
  have eq:B*(p.n:ℝ)/p.R^2=η:=by dsimp only [B];rw [rn];field_simp
  have fee : c*g^2=1 := by dsimp only [c,g];field_simp
  have gam : p.R*g=p.γ:=by dsimp only [g];field_simp
  have gpos:0<g:=div_pos gp rp
  have tu:(T:ℝ)≤c^3/10^22:=(Nat.cast_le.mpr cap).trans (Nat.floor_le (by positivity))
  rw [←eq]
  by_cases mid:B≤c^16
  · exact five hn (by linarith only [large] : 100000≤c) gpos fee rp gam bp mid ep small acc T
      (tu.trans (div_le_self (by positivity) (by norm_num)))
  obtain ⟨A⟩:=Shooting.chooseCalendar large
  have hot:c^16≤B:=le_of_not_ge mid
  obtain ⟨x,match'⟩:=Shooting.fixed A.scale hot A.high
  have Kp:0<epochs A.δ:=by
    by_contra! e
    have z:=Nat.le_zero.mp e
    have q:=(SeparableLogisticThreeSampleTime.rounds A.scale.core.pos A.scale.core.tiny).1
    rw [z] at q;norm_num at q
  have Pp:0<pairs A.δ 16384:=by dsimp only [pairs];exact Nat.ceil_pos.mpr (by positivity [A.scale.core.pos])
  have prep:Shooting.Prepared x A.δ A.r B A.N A.burn:=
    ⟨A.scale,match',A.integer,A.odd,A.term,A.live,Kp,Pp⟩
  exact prep.miss hot A.high hn gpos rp gam fee acc T (Nat.cast_lt.mp (tu.trans_lt A.low))

end
end LongTails.Proofs.SeparableLogisticNestedPair
