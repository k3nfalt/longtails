import LongTails.Proofs.SeparableLogisticPairedClock.StepFloor
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
namespace LongTails.Proofs.SeparableLogisticPairedClock.Steps
noncomputable section
lemma allStepsOfHot {p:Params}{k:ℕ}(hn:k+1=(p.n:ℕ))(hk:2≤k){g Q:ℝ}
    (hg:0<g)(gg:g^2≤1/64)(rp:0<p.R)(scale:p.R*g=p.γ)(ep:0<p.ε)(eu:p.ε<Real.log 2)
    {T:ℕ}(hq:1024≤Q)(hT:(T:ℝ)≤Q)(acc:(p.n:ℝ)*p.ε*Q^12≤1)
    (hot:∀b:ℝ,Q^8≤b→∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val (b*(p.n:ℝ)/p.R^2))^[j] 0))
    (B:ℝ)(bp:0<B):∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val (B*(p.n:ℝ)/p.R^2))^[j] 0):=by
  by_cases high:Q^8≤B
  · exact hot B high
  by_cases t:T=0
  · subst T
    obtain ⟨I,H⟩:=hot _ le_rfl
    refine ⟨I,?_⟩
    intro j hj
    have z:j=0:=by omega
    rw [z];exact H 0 le_rfl
  apply anyHorizon hn hk hg gg rp scale bp ep eu T (by omega)
  have q1:1≤Q:=by linarith only [hq]
  have E:0≤(p.n:ℝ)*p.ε:=by positivity
  have x:B*g^2≤Q^8:=by
    apply le_trans _ (le_of_not_ge high)
    exact mul_le_of_le_one_right bp.le (by linarith only [gg])
  have y:B*g^2*T≤Q^9:=by
    simpa only [show (9:ℕ)=8+1 by rfl,pow_succ] using mul_le_mul x hT (Nat.cast_nonneg T) (pow_nonneg (by linarith only [q1]) 8)
  have q9:1≤Q^9:=one_le_pow₀ q1
  have q3:8192≤Q^3:=by
    have big:=pow_le_pow_left₀ (by norm_num:0≤(1024:ℝ)) hq 3
    norm_num at big;linarith only [big]
  have prod:4096*(1+B*g^2*T)≤Q^12:=by
    rw [show (12:ℕ)=9+3 by rfl,pow_add]
    nlinarith only [y,q9,mul_le_mul_of_nonneg_left q3 (show 0≤Q^9 by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_left prod E,acc]
end
end LongTails.Proofs.SeparableLogisticPairedClock.Steps
