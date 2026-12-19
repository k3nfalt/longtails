import LongTails.Proofs.FeedbackDeadline
import LongTails.Proofs.FeedbackPayload

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

namespace Trial

variable {p : Params} (a : Trial p)

def idleAt (k : ℕ) : Local (Point p) := ⟨a.history k,none⟩

def busyAt (k : ℕ) (t : Time) : Local (Point p) :=
  ⟨a.history k,some (t,request a.c (a.state k))⟩

def flight (i : Fin 2) (k : ℕ) (t : Time) : Link :=
  some (t,1-i,a.msg i k)

lemma ans₀ (k : ℕ) (t s : Time) :
    a.O.answer (a.os (a.busyAt k t) (a.idleAt k) none) s =
      if t ≤ s then some ((0, .computed (a.data 0 k)),
        a.os (a.idleAt (k+1)) (a.idleAt k) none) else none := by
  have h : List.finRange 2 = [0,1] := rfl
  by_cases ht : t ≤ s <;>
    simp only [Oracle.answer, os, O, system, h, engine, busyAt, idleAt, channel,
      List.findSome?_cons, Matrix.cons_val_one, Matrix.cons_val_zero, ht,
      ite_true,ite_false, Option.map_some,Option.map_none, List.findSome?_nil,
      change₀]
  rfl

lemma ans₁ (k : ℕ) (t s : Time) :
    a.O.answer (a.os (a.idleAt (k+1)) (a.busyAt k t) none) s =
      if t ≤ s then some ((1, .computed (a.data 1 k)),
        a.os (a.idleAt (k+1)) (a.idleAt (k+1)) none) else none := by
  have h : List.finRange 2 = [0,1] := rfl
  by_cases ht : t ≤ s <;>
    simp only [Oracle.answer, os, O, system, h, engine, busyAt, idleAt, channel,
      List.findSome?_cons, Matrix.cons_val_one, Matrix.cons_val_zero, ht,
      ite_true,ite_false, Option.map_some,Option.map_none, List.findSome?_nil,
      change₁]
  rfl

lemma ans_link (k j : ℕ) (i : Fin 2) (t s : Time) :
    a.O.answer (a.os (a.idleAt (k+1)) (a.idleAt j) (a.flight i k t)) s =
      if t ≤ s then some ((1-i, .received (a.msg i k)),
        a.os (a.idleAt (k+1)) (a.idleAt j) none) else none := by
  have h : List.finRange 2 = [0,1] := rfl
  by_cases ht : t ≤ s <;>
    simp only [Oracle.answer, os, O, system, h, engine, flight, idleAt, channel,
      List.findSome?_cons, Matrix.cons_val_one, Matrix.cons_val_zero, ht,
      ite_true,ite_false, Option.map_some,Option.map_none, List.findSome?_nil]

lemma ans_idle (k : ℕ) (s : Time) :
    a.O.answer (a.os (a.idleAt k) (a.idleAt k) none) s = none := rfl

def aligned (k : ℕ) :=
  left a.c (a.state k) (a.z k 0) (a.msg 1 k) = a.state (k+1) ∧
  right a.c (a.state k) (a.z k 1) (a.msg 0 k) = a.state (k+1)

lemma synchronized {f : Point p → ℝ} {u : Point p}
    (h : a.Calibrated) (H : a.Geometry f u) (k : ℕ) : a.aligned k := by
  have h₁ : k = 0 → size (a.z k 0 + a.z k 1) ≤ bound p a.c := by
    rintro rfl
    exact a.first h H
  have h₂ : k = 0 → size (a.z k 1 + a.z k 0) ≤ bound p a.c := by
    rw [add_comm]
    exact h₁
  unfold aligned left right msg
  rw [index, FeedbackColoring.recover _ _ h₂, FeedbackColoring.recover _ _ h₁,
    ← pair (a.z k), next_state]
  exact ⟨rfl,rfl⟩

end Trial

end

end LongTails.Proofs.TimedFeedback
