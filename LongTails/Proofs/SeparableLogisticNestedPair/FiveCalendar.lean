import LongTails.Proofs.SeparableLogisticNestedPair.CoreGates
import LongTails.Proofs.SeparableLogisticNestedPair.ExpandedVisits
import LongTails.Proofs.SeparableLogisticNestedPair.ModularRead
import LongTails.Proofs.SeparableLogisticNestedPair.SweepGuards

namespace LongTails.Proofs.SeparableLogisticNestedPair

open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticPivotClock (Tick)
open SeparableLogisticNominalScores (Action)
open ExpandedClock (Visit rank rankRow rankFirst horizon gateTick date gateDate microSlot visitAt)
noncomputable section

inductive Pivot (K P J : ℕ)
  | core (k : Fin K) (a : Gate P)
  | aux (k : Fin K) (s : Fin (2*P)) (j : Fin J) (plus : Bool)
  | joint (k : Fin K) (plus : Bool)
deriving Fintype, DecidableEq

inductive Mark (K P J : ℕ)
  | half
  | sat (hot : Bool)
  | gate (p : Pivot K P J)
deriving DecidableEq

def Mark.tail {K P J : ℕ} : Mark K P J → Option Bool
  | .sat hot => some hot
  | _ => none

def Mark.ofCore {K P J : ℕ} : Action K P → Mark K P J
  | .half => .half
  | .saturated hot => .sat hot
  | .pivot k a => .gate (.core k a)

def mark {K P J : ℕ} (N e : ℤ) : Visit K P J → Fin 5 → Mark K P J
  | .aux k s j plus => ![.sat false,.sat false,.sat false,
      if plus then .gate (.aux k s j true) else .sat false,
      if plus then .sat false else .gate (.aux k s j false)]
  | .old x =>
    let old := SeparableLogisticPivotActions.read N x
    let A (plus : Bool) := match x with
      | .start => .half
      | .burn y => .sat (decide (ModularRead.value N e y < 0))
      | .third k => .gate (.joint k plus)
      | _ => .sat false
    ![.ofCore (old 0),.ofCore (old 1),.ofCore (old 2),A true,A false]

def sourceAddress {K P J : ℕ} (b : ℕ) : Pivot K P J → Fin (horizon b K P J) × Fin 5
  | .core k a => (gateDate J b k a,((SeparableLogisticPivotClock.location a).2).castLE (by decide))
  | .aux k s j plus => (date b k s (microSlot j plus),if plus then 3 else 4)
  | .joint k plus => (gateDate J b k (.third : Gate P),if plus then 3 else 4)

lemma marked_at {K P J : ℕ} (b : ℕ) (N e : ℤ) (p : Pivot K P J) :
    mark N e (visitAt N b (sourceAddress b p).1) (sourceAddress b p).2 = .gate p := by
  cases p with
  | core k a =>
    cases a with
    | third => rw [sourceAddress,ExpandedClock.locateCore];rfl
    | initial => rw [sourceAddress,ExpandedClock.locateCore];rfl
    | pair i fst => rw [sourceAddress,ExpandedClock.locateCore];cases fst <;> rfl
  | aux k s j plus => rw [sourceAddress,ExpandedClock.locateMicro];cases plus <;> rfl
  | joint k plus => rw [sourceAddress,ExpandedClock.locateCore];cases plus <;> rfl

structure Model (K P J : ℕ) where
  δ : ℝ
  r : ℝ
  a : ℝ
  Kx : ℝ
  b : ℝ
  g : ℝ
  h : ℝ
  gates : Gates K P J

namespace Model

variable {K P J : ℕ}

def q (w : Model K P J) := 1-2*w.Kx

def block (w : Model K P J) (k : Fin K) (s : Fin (2*P)) := blockAt w.δ w.r w.a w.gates k s
def after (w : Model K P J) := afterBlock w.δ w.r w.a w.q w.b w.gates
def track (w : Model K P J) (k : Fin K) (s : Fin (2*P)) :=
  rewind w.q w.b (w.block k s) (w.after (blockNo k s))
def coreWeight (w : Model K P J) := gateWeight w.δ w.r w.a w.gates

def middleMass (w : Model K P J) (k : Fin K) :=
  resetMass w.Kx w.b w.g w.h (w.coreWeight k .third) (w.after (k.val*(2*P))) (w.gates.mid k)

def weight (w : Model K P J) : Pivot K P J → ℝ
  | .core k a => w.coreWeight k a
  | .joint k plus => if plus then (w.middleMass k).p else (w.middleMass k).m
  | .aux k s j plus =>
    let a := w.block k s
    let state := w.track k s j
    if plus then first state (a.left j) else second w.q state (a.left j) (a.right j)

def amount (w : Model K P J) : Mark K P J → ℝ
  | .half => 1/2
  | .sat hot => if hot then 1 else 0
  | .gate p => w.weight p

def coreChart (w : Model K P J) (k : Fin K) : Gate P → Scores
  | .third => w.gates.mid k
  | .initial => shift (w.b * w.coreWeight k .initial) (w.gates.mid k)
  | .pair i fst => w.track k (rank i fst) 0

def macroChart (w : Model K P J) (k : Fin K) (s : Fin (2*P)) (j : Fin J) (plus : Bool) :=
  let a := w.block k s
  let st := w.track k s j
  if plus then beforeFirst w.q st (a.left j) else back w.q st (a.left j) (a.right j)

lemma aux_read (w : Model K P J) (k : Fin K) (s : Fin (2*P)) (j : Fin J) (plus : Bool) :
    (if plus then (w.macroChart k s j plus).p else (w.macroChart k s j plus).m)=
      w.gates.smallRead k s j plus := by
  cases plus <;> simp [macroChart,beforeFirst,back,block,blockAt,j.isLt]

def calendarMark (_w : Model K P J) (N : ℤ) (b t : ℕ) : Fin 5 → Mark K P J :=
  if h : t<horizon b K P J then mark N (ModularRead.excess N (t-1)) (visitAt N b ⟨t,h⟩)
  else fun _ => .half

def coefficients (w : Model K P J) (N : ℤ) (b : ℕ) : ℕ → Fin 5→ℝ
  | 0 => 0
  | t+1 => fun i=>w.coefficients N b t i+w.amount (w.calendarMark N b t i)

lemma named_dose (w : Model K P J) (N : ℤ) (b : ℕ) (p : Pivot K P J) :
    let j := sourceAddress b p
    w.amount (w.calendarMark N b j.1 j.2)=w.weight p := by
  intro j
  rw [calendarMark,dite_eq_left j.1.isLt]
  exact congrArg w.amount (marked_at b N _ p)

end Model
end
end LongTails.Proofs.SeparableLogisticNestedPair
