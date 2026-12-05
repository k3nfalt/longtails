import LongTails.Proofs.SeparableLogisticIsotonic.CalendarDuration
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPhysical
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarSmall
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarResult
noncomputable section
open CalendarNumbers CalendarPrice CalendarSource CutTree LogisticRenewal.Thermal
open LongTails.Setups.SeparableLogisticLossGD SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticContactStep
attribute [local instance] Bank.ng Bank.ip Bank.fd Bank.ft Bank.di

lemma largeStep {p:Params} {m z C P:ℝ} (X:Window m C p.ε z)
    (one:1≤m) (virt:m≤(p.n:ℝ)) (top:P≤2*z^4) (ex:P=(p.R/p.γ)^2) {d:ℕ}
    (run:let h:=scale m C p.ε
         let V:=(z^8)^3*(root h z)^2
         ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ W (131072*h) C≤(2:ℝ)^(3*d+24)*z^4868*B.trace.length)
    (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} {T:ℕ}
    (large:scale m C p.ε*z^4868≤η*p.R^2)
    (cost:(T:ℝ)*(scale m C p.ε*z^4868*p.ε)*(2:ℝ)^(3*d+24)≤C):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let h:=scale m C p.ε
  let θ:=h*z^4868
  let L:ℝ:=2^(3*d+24)
  have lp:0<L:=pow_pos (by norm_num:(0:ℝ)<2) _
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have c1:1≤C:=by linarith only [X.floor,X.large]
  obtain ⟨mh,cross,_⟩:=Balance.crossing one c1 X.acc
  have hp:0<h:=X.pop.trans_le mh
  have ep:=X.acc
  have tp:0<θ:=mul_pos hp (pow_pos zp _)
  change (T:ℝ)*(θ*p.ε)*L≤C at cost
  obtain ⟨B,room,len⟩:=run
  change W (131072*h) C≤L*z^4868*B.trace.length at len
  have time:T≤B.trace.length:=by
    apply (Nat.cast_le (α:=ℝ)).mp
    apply le_of_mul_le_mul_right (a:=L*(θ*p.ε)) _ (mul_pos lp (mul_pos tp ep))
    calc
      _ ≤ C:=by nlinarith only [cost]
      _ ≤ h*p.ε*(W (131072*h) C):=cross
      _ ≤ _:=by dsimp only [θ];nlinarith only [mul_le_mul_of_nonneg_left len (mul_pos hp ep).le]
  obtain ⟨pop,funding,heat,acc,_,_⟩:=resources X
  let g:=p.γ/p.R
  have gp:0<g:=div_pos yp rp
  have id:g^2*P=1:=by dsimp only [g];rw [ex];field_simp
  have v1:1≤(z^8)^3*(root h z)^2:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ (one_le_pow₀ z1)) (one_le_pow₀ (roots X).2.2.2.2.1)
  have H:=B.valid
  rw [←pow_mul z 32 100] at H
  have ck:P≤z^3200:=by
    nlinarith only [top,pow_le_pow_right₀ z1 (by decide:5≤3200),mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 4)]
  have r0:2048≤z^3210:=le_trans (by linarith only [X.large]:2048≤z) (by simpa only [pow_one] using pow_le_pow_right₀ z1 (by decide:1≤3210))
  have ac:θ*p.ε≤1:=by nlinarith only [acc,mul_le_mul_of_nonneg_left one (mul_pos tp ep).le,show θ=h*z^4868 from rfl]
  obtain ⟨I,fail⟩:=CalendarInteger.hard B.trace H (one_le_pow₀ z1) v1 (by simpa only [pow_one] using pow_le_pow_right₀ v1 (by decide:1≤4))
    r0 room ck rp gp (by dsimp only [g];field_simp) id he (pop.trans virt) funding heat ac large
  exact ⟨I,fun j hj=>fail j (hj.trans time)⟩

lemma realized {p:Params} {z C P:ℝ} (X:Window (p.n:ℝ) C p.ε z)
    (src:C≤P) (top:P≤2*z^4) (ex:P=(p.R/p.γ)^2) {d:ℕ}
    (run:let h:=scale (p.n:ℝ) C p.ε
         let V:=(z^8)^3*(root h z)^2
         ∃B:Bank V (z^32),16+‖B.trace.axis‖^2≤P ∧ W (131072*h) C≤(2:ℝ)^(3*d+24)*z^4868*B.trace.length)
    (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊C/((2:ℝ)^(3*d+24)*z^4868*scale (p.n:ℝ) C p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let h:=scale (p.n:ℝ) C p.ε
  let θ:=h*z^4868
  let L:ℝ:=2^(3*d+24)
  have l0:4096≤L:=by
    have lo:12≤3*d+24:=by omega
    exact le_trans (by norm_num : (4096:ℝ)≤2^12) (pow_le_pow_right₀ (by norm_num) lo)
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have c1:1≤C:=by linarith only [X.floor,X.large]
  have cp:=zero_lt_one.trans_le c1
  obtain ⟨nh,_,_⟩:=Balance.crossing n1 c1 X.acc
  have hp:0<h:=X.pop.trans_le nh
  have ep:=X.acc
  have tp:0<θ:=mul_pos hp (pow_pos zp _)
  have den:0<L*z^4868*h*p.ε:=by positivity
  have f:(T:ℝ)≤C/(L*z^4868*h*p.ε):=((Nat.cast_le (α:=ℝ)).mpr fund).trans (Nat.floor_le (div_nonneg cp.le den.le))
  have cost: (T:ℝ)*(θ*p.ε)*L≤C:=by
    convert (le_div_iff₀ den).mp f using 1; dsimp only [θ];ring
  by_cases small:η*p.R^2≤θ
  · exact CalendarSmall.hard X src top ex he rp yp step small ((mul_le_mul_of_nonneg_left l0 (mul_nonneg (Nat.cast_nonneg T) (mul_pos tp ep).le)).trans (cost.trans src))
  exact largeStep X n1 le_rfl top ex run he rp yp (le_of_lt (lt_of_not_ge small)) cost

lemma hard {p:Params} {z C:ℝ} (X:Window (p.n:ℝ) C p.ε z) (rich:z^2≤C) (ex:C=(p.R/p.γ)^2)
    (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ) {η:ℝ} (step:0<η) {T:ℕ}
    (fund:T≤⌊C/((2:ℝ)^(3*rounds+24)*z^4868*scale (p.n:ℝ) C p.ε*p.ε)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=
  realized X le_rfl X.top ex (duration X rich) he rp yp step fund

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarResult
