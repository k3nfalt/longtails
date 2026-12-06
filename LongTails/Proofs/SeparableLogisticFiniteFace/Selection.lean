import LongTails.Proofs.SeparableLogisticFiniteFace.Execution
import LongTails.Proofs.SeparableLogisticIntervals.Public
import LongTails.Proofs.SeparableLogisticAccuracyRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticFiniteFace
namespace LongTails.Proofs.SeparableLogisticFiniteFace

open scoped Classical in
lemma rendered (p:Params):
    let c:=(p.R/p.γ)^2
    let C:=2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2)
    let J:=⌈Real.log (16*c*max (p.n:ℝ) (1/p.ε))/Real.log 2⌉₊
    let N:ℕ:=p.n
    let Z:=⌈16*(p.n:ℝ)*c⌉₊+LongTails.Theorems.SeparableLogisticIntervals.binom (N+J) N*
      LongTails.Theorems.SeparableLogisticIntervals.binom (N+⌈2700*c⌉₊) N+1
    let F:=if 6≤N ∧ N≤24 ∧ (N:ℝ)*p.ε≤1 ∧ c-C≤1/10^15 then
      min ⌈10^18*((N:ℝ)+Real.log (2/p.ε)/Real.log (4/max p.ε (c-C)))⌉₊ Z
    else Z
    F=available p:=by
  dsimp only [available,eligible,price,LongTails.Algorithms.SeparableLogisticIntervalChoice.cap,LongTails.Theorems.SeparableLogisticIntervals.binom]
  split <;> rename_i h
  · simp only [h, and_self, ite_true]
  · simp only [h, ite_false]

lemma oldCap (p:Params):available p≤LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p:=by
  classical
  unfold available
  split
  · exact min_le_right ..
  · exact le_rfl

lemma enough {p:Params}(D:Instance p)(gp:0<p.γ)(ep:0<p.ε)(O:Oracle (Point p) (Point p × Bool))
    (law:spec.admissible p D O){T:ℕ}(cap:available p≤T):
    0<stepSize p ∧ ∀(s:(gd p (stepSize p)).Seed)(ξ:(k:ℕ)→O.Seed k),
      loss D.val (execute O (gd p (stepSize p)) (fun _=>T) s ξ)≤p.ε:=by
  classical
  let old:=LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p
  by_cases take:eligible p ∧ price p<old
  · have ok:=success D gp ep take.1.1 take.1.2.1 (SeparableLogisticIntervals.price_one_of_instance D gp) take.1.2.2.2 O law
    have raw:=cost p ep take.1.1 take.1.2.2.1 take.1.2.2.2
    have pay:count p≤price p:=by dsimp only [price];exact_mod_cast raw.trans (Nat.le_ceil _)
    rw [available,ite_eq_left take.1,min_eq_left take.2.le] at cap
    rw [stepSize,ite_eq_left take]
    refine ⟨ok.1,fun s ξ=>?_⟩
    have hit:=ok.2 s ξ
    rw [execute_stopped p D _ O law] at hit ⊢
    exact SeparableLogisticAccuracyRange.stopped_later _ _ (pay.trans cap) hit
  · have eq:available p=old:=by
      unfold available;split
      next yes=>exact min_eq_right (le_of_not_gt (fun h=>take ⟨yes,h⟩))
      next _=>rfl
    rw [eq] at cap
    rw [stepSize,ite_eq_right take]
    have ok:=SeparableLogisticIntervals.executed D gp ep O law
    refine ⟨ok.1,fun s ξ=>?_⟩
    have hit:=ok.2 s ξ
    change loss D.val (execute O (gd p (LongTails.Algorithms.SeparableLogisticIntervalChoice.stepSize p))
      (fun _=>LongTails.Algorithms.SeparableLogisticIntervalChoice.limit p.n (p.γ/(2*p.R)) (min (1/2) ((p.n:ℝ)*p.ε/2))) s ξ)≤p.ε at hit
    rw [execute_stopped p D _ O law] at hit ⊢
    exact SeparableLogisticAccuracyRange.stopped_later _ _ ((SeparableLogisticIntervals.cap_suffices D gp ep).trans cap) hit

end LongTails.Proofs.SeparableLogisticFiniteFace
