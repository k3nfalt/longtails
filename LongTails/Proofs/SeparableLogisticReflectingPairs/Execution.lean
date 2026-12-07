import LongTails.Proofs.SeparableLogisticReflectingPairs.Plan
import LongTails.Proofs.SeparableLogisticAdjacentPairs.Plan
open Real LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
namespace LongTails.Proofs.SeparableLogisticReflectingPairs
noncomputable section

def offer (n:ℕ)(c E:ℝ):ℕ:=
  let h:=⌈2*(n:ℝ)/sqrt c⌉₊
  let d:=(n-h)/2-1
  if 0<d ∧ 16*(n:ℝ)≤c ∧ E≤1/8192 then count n (2*(d+1)) d c E else 0

lemma selected {p:Params} (P:Instance p) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    {T:ℕ}(lim:T≤offer p.n ((p.R/p.γ)^2) ((p.n:ℝ)*p.ε)) (η:ℝ) (ηp:0<η):
    ∃D:Instance p,∀t≤T,p.ε<loss D.val ((stoppedStep D.val η)^[t] 0):=by
  by_cases z:T=0
  · subst T;exact ⟨P,fun j hj=>by simpa only [Nat.eq_zero_of_le_zero hj,Function.iterate_zero_apply,loss_zero] using eu⟩
  let n:ℕ:=p.n
  let c:=(p.R/p.γ)^2
  let E:=(p.n:ℝ)*p.ε
  let h:=⌈2*(n:ℝ)/sqrt c⌉₊
  let d:=(n-h)/2-1
  change T≤(if 0<d ∧ 16*(n:ℝ)≤c ∧ E≤1/8192 then count n (2*(d+1)) d c E else 0) at lim
  split at lim
  next gates =>
    obtain ⟨rank,space,small⟩:=gates
    have cp:0<c:=sq_pos_of_pos (div_pos rp gp)
    have np:0<(n:ℝ):=by exact_mod_cast p.n.pos
    have bound:d≤(n-h)/2-1:=le_rfl
    obtain ⟨room,fit⟩:=LongTails.Proofs.SeparableLogisticAdjacentPairs.rowFit np cp rank bound
    have nr:4≤n:=by dsimp only [d] at rank;omega
    have price:64≤c:=by linarith only [space, show (4:ℝ)≤n by exact_mod_cast nr]
    obtain ⟨F⟩:=paidPlan (p:=p) ep rank room space price fit small (by omega) lim
    exact F.hard P rp gp ep eu η ηp
  next => omega

lemma execution {p:Params} (P:Instance p) (rp:0<p.R) (gp:0<p.γ) (ep:0<p.ε) (eu:p.ε<log 2)
    (η:ℝ) (ηp:0<η):
    ∃D:Instance p,∀t≤offer p.n ((p.R/p.γ)^2) ((p.n:ℝ)*p.ε),∀O:OracleTemplate.Oracle (Point p) (Point p×Bool),
      spec.admissible p D O→∀(seed:(gd p η).Seed)(ξ:(k:ℕ)→O.Seed k),
      p.ε<loss D.val (OracleTemplate.execute O (gd p η) (fun _=>t) seed ξ):=by
  obtain ⟨D,hard⟩:=selected P rp gp ep eu le_rfl η ηp
  refine ⟨D,fun t ht O ad seed ξ=>?_⟩
  rw [execute_stopped p D η O ad t seed ξ]
  exact hard t ht
end
end LongTails.Proofs.SeparableLogisticReflectingPairs
