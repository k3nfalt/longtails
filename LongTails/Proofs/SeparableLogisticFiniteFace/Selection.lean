import LongTails.Proofs.SeparableLogisticFiniteFace.Execution
import LongTails.Proofs.SeparableLogisticVirtualFace.Execution
import LongTails.Proofs.SeparableLogisticIntervals.Public
import LongTails.Proofs.SeparableLogisticAccuracyRange

open LongTails.Setups.SeparableLogisticLossGD OracleTemplate
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Algorithms.SeparableLogisticFiniteFace
namespace LongTails.Proofs.SeparableLogisticFiniteFace

private lemma common (a x y:ℕ): a+min x y+1=min (a+x+1) (a+y+1):=by omega

open scoped Classical in
lemma rendered (p:Params):
    let c:=(p.R/p.γ)^2
    let C:=2+(p.n:ℝ)^2/(((p.n:ℝ)-2)^2-2)
    let J:=⌈Real.log (16*c*max (p.n:ℝ) (1/p.ε))/Real.log 2⌉₊
    let N:ℕ:=p.n
    let Z := LongTails.Theorems.SeparableLogisticIntervals.binom (N+J) N*
      LongTails.Theorems.SeparableLogisticIntervals.binom (N+⌈2700*c⌉₊) N
    let b := 3*((N:ℝ)-c)+5
    let d := ⌊c+1+(b-Real.sqrt (b^2+108*((N:ℝ)-4)))/108⌋₊+1
    let V := if 5≤N then min ((1+(J+1)*⌈1024*(N:ℝ)*c^2⌉₊)^d) Z else Z
    let U := ⌈16*(N:ℝ)*c⌉₊+V+1
    let F:=if 5≤N ∧ N≤24 ∧ (N:ℝ)*p.ε≤1 ∧ c-C≤1/10^15 then
      min ⌈10^18*((N:ℝ)+Real.log (2/p.ε)/Real.log (4/max p.ε (c-C)))⌉₊ U
    else U
    F=available p:=by
  dsimp only [available,eligible,price,intervalBound,LongTails.Algorithms.SeparableLogisticVirtualFace.root,LongTails.Algorithms.SeparableLogisticVirtualFace.rank,LongTails.Algorithms.SeparableLogisticVirtualFace.cap,LongTails.Algorithms.SeparableLogisticVirtualFace.bound,LongTails.Algorithms.SeparableLogisticIntervalChoice.cap,LongTails.Theorems.SeparableLogisticIntervals.binom]
  by_cases h:5≤(p.n:ℕ) <;> simp only [h,ite_true,ite_false,common]

lemma oldCap (p:Params):available p≤LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p:=by
  classical
  have h:intervalBound p≤LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p:=by
    unfold intervalBound;split
    · exact min_le_right ..
    · rfl
  unfold available;split
  · exact (min_le_right ..).trans h
  · exact h

lemma enough {p:Params}(D:Instance p)(gp:0<p.γ)(ep:0<p.ε)(O:Oracle (Point p) (Point p × Bool))
    (law:spec.admissible p D O){T:ℕ}(cap:available p≤T):
    0<stepSize p ∧ ∀(s:(gd p (stepSize p)).Seed)(ξ:(k:ℕ)→O.Seed k),
      loss D.val (execute O (gd p (stepSize p)) (fun _=>T) s ξ)≤p.ε:=by
  classical
  let old:=intervalBound p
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
    by_cases use:5≤(p.n:ℕ) ∧ LongTails.Algorithms.SeparableLogisticVirtualFace.cap p <
        LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p
    · have v:=LongTails.Proofs.SeparableLogisticVirtualFace.executed D gp ep use.1 O law
      have pay:LongTails.Algorithms.SeparableLogisticVirtualFace.cap p≤T:=by
        simpa only [old,intervalBound,ite_eq_left use.1,min_eq_left use.2.le] using cap
      rw [intervalStep,ite_eq_left use]
      refine ⟨v.1,fun s ξ=>?_⟩
      have hit:=v.2 s ξ
      rw [execute_stopped p D _ O law] at hit ⊢
      exact SeparableLogisticAccuracyRange.stopped_later _ _ pay hit
    · have pay:LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p≤T:=by
        have h:old=LongTails.Algorithms.SeparableLogisticIntervalChoice.cap p:=by
          dsimp only [old,intervalBound];split
          next yes=>exact min_eq_right (le_of_not_gt (fun h=>use ⟨yes,h⟩))
          next _=>rfl
        simpa only [h] using cap
      rw [intervalStep,ite_eq_right use]
      have ok:=SeparableLogisticIntervals.executed D gp ep O law
      refine ⟨ok.1,fun s ξ=>?_⟩
      have hit:=ok.2 s ξ
      change loss D.val (execute O (gd p (LongTails.Algorithms.SeparableLogisticIntervalChoice.stepSize p))
        (fun _=>LongTails.Algorithms.SeparableLogisticIntervalChoice.limit p.n (p.γ/(2*p.R)) (min (1/2) ((p.n:ℝ)*p.ε/2))) s ξ)≤p.ε at hit
      rw [execute_stopped p D _ O law] at hit ⊢
      exact SeparableLogisticAccuracyRange.stopped_later _ _ ((SeparableLogisticIntervals.cap_suffices D gp ep).trans pay) hit

end LongTails.Proofs.SeparableLogisticFiniteFace
