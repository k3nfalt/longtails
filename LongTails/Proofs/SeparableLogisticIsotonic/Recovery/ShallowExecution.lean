import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.EmpiricalExecution
import LongTails.Proofs.SeparableLogisticIsotonic.Recovery.SourceCompiler
import LongTails.Proofs.SeparableLogisticIsotonic.VirtualPopulation

namespace LogisticRenewal.PilotLedger.Snapshot
noncomputable section
open LongTails.Proofs.SeparableLogisticIsotonic LongTails.Algorithms.SeparableLogisticContactStep
open LongTails.Setups.SeparableLogisticLossGD LongTails.Proofs.SeparableLogisticExecution
open CalendarSource CalendarPrice CalendarNumbers CalendarPitch
attribute [local instance] Bank.ng Bank.ip Bank.ft Bank.di Bank.fd
lemma shallowAt {p:Params} {m Z P A η:ℝ} {T K:ℕ} (X:CalendarNumbers.Window m P p.ε Z)
    (low:8589934592*Z≤P) (big:(2:ℝ)^110≤A) (wide:A^550≤Z) (high:Z≤4*A^600)
    (price:P≤2^82*A^894) (run:Realizes p m Z P η T K)
    (fund:let F:ℝ:=2^95*A^440
          let u:=P-4*F
          T≤⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*Z^4868)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  let F:ℝ:=2^95*A^440
  let u:=P-4*F
  have zp:0<Z:=by linarith only [X.large]
  have a1:1≤A:=by linarith only [big]
  have ap:=zero_lt_one.trans_le a1
  have mult:(2:ℝ)^95≤A^110:=by linarith only [big,show A≤A^110 by simpa only [pow_one] using pow_le_pow_right₀ a1 (by decide:1≤110)]
  have fz:F≤Z:=(mul_le_mul_of_nonneg_right mult (pow_nonneg ap.le 440)).trans (by simpa only [←pow_add] using wide)
  have src:u≤P:=sub_le_self _ (by dsimp [F];positivity)
  have floor:2147483648*Z≤u:=by dsimp only [u];linarith only [low,fz,zp]
  have Y:CalendarNumbers.Window m u p.ε Z:={X with floor:=floor,top:=src.trans X.top}
  have n1:1≤(p.n:ℝ):=by exact_mod_cast (show 1≤(p.n:ℕ) from p.n.pos)
  have hp:=(zero_lt_one.trans_le n1).trans_le (Balance.crossing n1 (by linarith only [floor,X.large]:1≤u) X.acc).1
  have ds:((1:ℕ):ℝ)≤Z/100:=by push_cast;linarith only [X.large]
  change T≤⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*Z^4868)⌋₊ at fund
  rw [show (8:ℝ)=2^(3*1:ℕ) by norm_num,priceForm X.acc hp zp 1 K] at fund
  apply run Y src _ fund
  apply durationWith Y 1 ds
  obtain ⟨half,extra⟩:=coin X.large floor (k:=1) le_rfl ds
  apply banksWith Y half extra (fun v=>v+(F-26))
  · intro b b1 bc v1 area
    exact leafFromCompiler (certifiedCompiler big) big wide high (src.trans price) b1 bc v1 area
  · intro a b d e _ _ _ _ sum
    change a+b+d+e=discounted Z u 1+27 at sum
    dsimp only [u] at extra sum
    linarith only [sum,extra]
lemma shallowHard {p:Params} {z Z P A η:ℝ} (logn:z=Real.log (p.n:ℝ)) (eq:Z=min z (-Real.log p.ε/3))
    (win:10000000000≤Z ∧ 8589934592*Z≤P ∧ P≤2*Z^4 ∧ 2*z≤ -Real.log p.ε ∧ -Real.log p.ε≤6*z)
    (big:(2:ℝ)^110≤A) (wide:A^550≤Z) (high:Z≤4*A^600) (price:P≤2^82*A^894)
    (ex:P=(p.R/p.γ)^2) (ep:0<p.ε) (he:p.ε<Real.log 2) (rp:0<p.R) (yp:0<p.γ)
    (non:Nonempty (Instance p)) (step:0<η) {T:ℕ}
    (fund:let K:ℕ:=if 3*z≤ -Real.log p.ε then 24 else 169
          let F:ℝ:=2^95*A^440
          let u:=P-4*F
          T≤⌊u/(scale (p.n:ℝ) u p.ε*p.ε)/8/(2^K*Z^4868)⌋₊):
    ∃I:Instance p,∀j≤T,p.ε<loss I.val ((stoppedStep I.val η)^[j] 0):=by
  obtain ⟨m,X,run⟩:=VirtualPopulation.window (T:=T) logn eq win.1 win.2.1 win.2.2.1 win.2.2.2.1 win.2.2.2.2 ex ep he rp yp non step
  exact shallowAt X win.2.1 big wide high price run fund
end
end LogisticRenewal.PilotLedger.Snapshot
