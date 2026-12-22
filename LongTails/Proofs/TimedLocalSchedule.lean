import LongTails.Proofs.TimedLocalExecution
import LongTails.Proofs.TimedLocalBudget

open MeasureTheory DistributedTemplate LongTails.Algorithms.TimedLocal
open LongTails.Setups.TimedPairedGradients
open LongTails.Proofs.DistributedQuantization

namespace LongTails.Proofs.TimedLocal

noncomputable section

variable {p : Params} {K R : ℕ} {q : ℝ} {g : Point p → p.Ω → Point p}
  {P : ProbabilityMeasure (Samples p)} {ξ : Samples p}

def slot (p : Params) (K k : ℕ) : Time :=
  ((k/2 : ℕ) : Time)*duration p K +
    if k%2 = 0 then 0 else K*p.h + p.b*payload p

def allowanceTime (p : Params) (K k : ℕ) : Time :=
  slot p K k + if k%2 = 0 then K*p.h else 2*K*p.h

lemma slot_next (p : Params) (K k : ℕ) :
    allowanceTime p K k + p.b * payload p = slot p K (k+1) := by
  unfold allowanceTime slot duration
  by_cases he : k%2 = 0
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_right (by omega : ¬(k+1)%2=0),
      show (k+1)/2=k/2 by omega]
    ring
  · rw [ite_eq_right he,ite_eq_right he,ite_eq_left (by omega : (k+1)%2=0),
      show (k+1)/2=k/2+1 by omega]
    push_cast
    ring

lemma frame_length (p : Params) (a : ℝ) (x : Point p) :
    (frame (send p a x)).length = payload p := by
  simp only [frame,List.length_append,send,message_length,List.length_replicate,payload]

lemma read_frame (p : Params) (a : ℝ) (x : Point p) :
    Algorithms.TimedLocal.read p a (frame (send p a x)) =
    Algorithms.TimedLocal.read p a (send p a x) := by
  have hl : (send p a x).length = p.d * width p := message_length _ _ _ _
  unfold Algorithms.TimedLocal.read frame
  rw [← hl,List.take_left,List.take_length]

def execution (p : Params) (K R : ℕ) (q : ℝ) (g : Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (ξ : Samples p) : Scenario p where
  a := schedule p K R q
  g := g
  P := P
  ξ := ξ
  start := slot p K
  cut := allowanceTime p K
  zero := by simp [slot]
  last := by simp [slot,schedule]
  work := by
    intro k _ v s
    unfold allowanceTime
    apply add_le_add_right
    simp only [schedule]
    split_ifs <;> simp [calls]
  wire := by
    intro k _ v s y
    rw [← slot_next]
    apply add_le_add_right
    have hh : (frame []).length ≤ payload p := by simp [frame,payload]
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply Nat.cast_le.mpr
    simp only [schedule,encodeMean]
    split_ifs <;> first | exact hh | exact (frame_length _ _ _).le

def shared (p : Params) (t : ℕ) (s : Value p) (v : Node p) : Data p :=
  if v = 0 then (s,0) else ((0,0),center p (mix t s.1 s.2))

def gathered (p : Params) (s : Value p) (a : Point p) (v : Node p) : Data p :=
  if v = 0 then (s,a) else ((0,0),0)

lemma gather_eq (t : ℕ) (s : Value p) :
    let S := execution p K R q g P ξ
    let c := center p (mix t s.1 s.2)
    gather p (delivered (S.words (2*t) (shared p t s)) 0) =
      estimate p K g c (ξ (2*t)) := by
  intro S c
  unfold gather estimate pool
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp [hi',delivered,Scenario.words,Scenario.resultAt,S,execution,schedule,shared,
    evaluate,encodeMean,read_frame,decodeMean,batch,c]

lemma gathered_state (t : ℕ) (s : Value p)
    (h : (execution p K R q g P ξ).state (2*t) = shared p t s) :
    (execution p K R q g P ξ).state (2*t+1) =
      gathered p s (estimate p K g (center p (mix t s.1 s.2)) (ξ (2*t))) := by
  funext v
  rw [Scenario.state,h]
  change (schedule p K R q).receive _ _ _ _ _ = _
  simp only [schedule,show 2*t%2 = 0 by omega,ite_true,gathered]
  by_cases hv : v = 0
  · subst v
    simp only [ite_true,shared]
    exact congrArg (Prod.mk s) (gather_eq (K:=K) (R:=R) (q:=q) (P:=P) (ξ:=ξ) (g:=g) t s)
  · simp [hv]

lemma root_value (t : ℕ) (s : Value p) :
    let S := execution p K R q g P ξ
    let a := estimate p K g (center p (mix t s.1 s.2)) (ξ (2*t))
    S.resultAt (2*t+1) (gathered p s a) 0 =
      epoch p K q g t s (ξ (2*t)) (ξ (2*t+1)) := by
  simp only [Scenario.resultAt,execution,schedule,show ¬(2*t+1)%2 = 0 by omega,
    show (2*t+1)/2 = t by omega,ite_false,gathered,ite_true,evaluate,epoch,Fin.val_zero]

lemma shared_state (t : ℕ) (s : Value p)
    (h : (execution p K R q g P ξ).state (2*t) = shared p t s) :
    (execution p K R q g P ξ).state (2*(t+1)) =
      shared p (t+1) (epoch p K q g t s (ξ (2*t)) (ξ (2*t+1))) := by
  funext v
  rw [show 2*(t+1)=2*t+1+1 by omega,Scenario.state,gathered_state t s h]
  change (schedule p K R q).receive _ _ _ _ _ = _
  have hr := root_value (K:=K) (R:=R) (q:=q) (P:=P) (ξ:=ξ) (g:=g) t s
  dsimp only at hr
  have he : ¬ (2*t+1)%2 = 0 := by omega
  simp only [schedule,he,ite_false,shared]
  by_cases hv : v = 0
  · subst v
    simp only [ite_true,hr]
  · simp [hv,delivered,Scenario.words,hr]
    simp only [execution,schedule,he,ite_false,ite_true,show (2*t+1)/2 = t by omega,read_frame,center]

lemma stages (n t : ℕ) (s : Value p)
    (h : (execution p K R q g P ξ).state (2*t) = shared p t s) :
    (execution p K R q g P ξ).state (2*(t+n)) =
      shared p (t+n) (train p K q g n t s (fun j => ξ (j+2*t))) := by
  induction n generalizing t s with
  | zero => simpa [train] using h
  | succ n ih =>
    have hn := ih (t+1) _ (shared_state t s h)
    rw [show t+n.succ=t+1+n by omega,train]
    simp only [Nat.zero_add,show 1+2*t=2*t+1 by omega,show ∀ j, j+2+2*t = j+2*(t+1) from
      fun j => by omega]
    exact hn

lemma scheduled (p : Params) (K R : ℕ) (q : ℝ) (g : Point p → p.Ω → Point p)
    (P : ProbabilityMeasure (Samples p)) (ξ : Samples p) (x : Unit) :
    execute (system p g P) (algorithm (schedule p K R q)) (R*duration p K) x ξ =
      (train p K q g R 0 (0,0) ξ).1 := by
  let S := execution p K R q g P ξ
  have h : S.state (2*0) = shared p 0 (0,0) := by
    funext v
    simp [Scenario.state,S,execution,schedule,shared,mix]
  have hh := stages R 0 (0,0) h
  simp only [Nat.zero_add,Nat.mul_zero,Nat.add_zero] at hh
  refine (S.executed x).trans ?_
  change (S.state (2*R) 0).1.1 = _
  rw [hh]
  simp [shared]

end

end LongTails.Proofs.TimedLocal
