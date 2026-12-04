import LongTails.Proofs.SeparableLogisticThreeSampleSeam
import LongTails.Proofs.SeparableLogisticThreeSampleFar
import LongTails.Proofs.SeparableLogisticRelay.VariableThermalAllSteps

namespace LongTails.Proofs.SeparableLogisticThreeSampleProfile

open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution Real

noncomputable def count (p:Params):ℕ:=
  let c:=(p.R/p.γ)^2
  let H:=1/sqrt p.ε
  let A:=min c H
  if (p.n:ℕ)=3 ∧ c*exp 100≤A^2 ∧ 10^10*exp (2*10^31)≤log A then
    ⌊c*min H (c*(1+log (max 1 (H/c))))/10^102⌋₊ else 0

lemma hard {p:Params} (I:Instance p) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    {η:ℝ} (rate:0<η) (t:ℕ) (le:t≤count p):
    ∃D:Instance p,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  let c:=(p.R/p.γ)^2;let H:=1/sqrt p.ε;let A:=min c H;let F:=H/c
  have hh:0<H:=one_div_pos.mpr (sqrt_pos.mpr ep)
  have cp:0<c:=sq_pos_of_pos (div_pos rp gp)
  have fp:0<F:=div_pos hh cp
  have ap:0<A:=lt_min cp hh
  by_cases h:(p.n:ℕ)=3 ∧ c*exp 100≤A^2 ∧ 10^10*exp (2*10^31)≤log A
  · have price:t≤⌊c*min H (c*(1+log (max 1 F)))/10^102⌋₊:=by simpa only [count,ite_eq_left h,c,A,H,F] using le
    have pos:0≤log (max 1 F):=log_nonneg (le_max_left ..)
    have paid:(t:ℝ)≤c*min H (c*(1+log (max 1 F)))/10^102:=(Nat.cast_le.mpr price).trans
      (Nat.floor_le (by positivity [le_min hh.le (mul_nonneg cp.le (by linarith only [pos]:0≤1+log (max 1 F)))]))
    have base:=SeparableLogisticThreeSampleSeam.middle rp gp ep h.1 rate t h.2.1 h.2.2
    change (t≤⌊c*A/10^97⌋₊ → _) at base
    by_cases small:F≤1
    · apply base;apply Nat.le_floor
      have eq:A=H:=min_eq_right ((div_le_one cp).mp small)
      rw [eq];nlinarith only [paid,mul_le_mul_of_nonneg_left (min_le_left H (c*(1+log (max 1 F)))) cp.le,mul_pos cp hh]
    have f1:1≤F:=(lt_of_not_ge small).le
    have eq:A=c:=min_eq_left ((one_le_div cp).mp f1)
    have Hc:c*F=H:=by dsimp only [F];field_simp
    have scale:p.ε*(c*F)^2=1:=by rw [Hc];dsimp only [H];rw [div_pow,one_pow,sq_sqrt ep.le];field_simp
    rw [max_eq_right f1] at paid
    have cost:(t:ℝ)≤c^2*(1+log F)/10^102:=by nlinarith only [paid,mul_le_mul_of_nonneg_left (min_le_right H (c*(1+log F))) cp.le]
    by_cases early:log F≤16384
    · apply base;rw [eq];apply Nat.le_floor
      nlinarith only [cost,mul_le_mul_of_nonneg_left early (sq_nonneg c),sq_nonneg c]
    have large:16384≤log F:=(lt_of_not_ge early).le
    have limit:(t:ℝ)≤c^2*log F/10^52:=by nlinarith only [cost,mul_le_mul_of_nonneg_left large (sq_nonneg c),sq_nonneg c]
    have deep:10^10*exp (2*10^31)≤log c:=eq ▸ h.2.2
    by_cases slow:F≤log c
    · obtain ⟨d,fail⟩:=LogisticUniformCollision.VariablePrice.all_steps h.1 rfl rp gp ep eu rate fp large slow deep scale.le
      exact ⟨d,fail t (Nat.le_floor limit)⟩
    have big:33/4+1/10^6≤c:=by linarith only [deep,add_one_le_exp (2*(10:ℝ)^31),log_le_sub_one_of_pos cp]
    exact SeparableLogisticThreeSampleFar.hard I rp gp ep eu h.1 rfl big cp fp scale large (le_of_not_ge slow) rate t limit
  · have z:t=0:=Nat.eq_zero_of_le_zero (by simpa only [count,ite_eq_right h,c,A,H,F] using le)
    subst t;exact ⟨I,by simpa only [Function.iterate_zero,id_eq,loss_zero] using eu⟩

end LongTails.Proofs.SeparableLogisticThreeSampleProfile
