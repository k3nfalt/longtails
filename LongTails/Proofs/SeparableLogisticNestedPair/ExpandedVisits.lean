import LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock

namespace LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
open SeparableLogisticPivotClock
open SeparableLogisticMixedPivots (Gate)

inductive Visit (K P J : ℕ) where
  | old (x : Tick K P)
  | aux (k : Fin K) (s : Fin (2*P)) (j : Fin J) (plus : Bool)
deriving DecidableEq

def localVisit {K P J : ℕ} (k : Fin K) (s : Fin (2*P)) (u : Fin (stride J)) : Visit K P J :=
  if h : u.val=0 then .old (.pair k (rankRow s) (rankFirst s))
  else .aux k s ⟨(u.val-1)/2,by have cap:=u.isLt;dsimp only [stride] at cap;omega⟩ (decide (u.val%2=1))

def visit {K P J : ℕ} : Tick K (pairs P J) → Visit K P J
  | .start => .old .start
  | .burn x => .old (.burn x)
  | .initial k => .old (.initial k)
  | .third k => .old (.third k)
  | .hot k => .old (.hot k)
  | .pair k i fst =>
    let t := rank i fst
    localVisit k (owner t) (offsetIn t)

def visitAt {K P J : ℕ} (N : ℤ) (b : ℕ) (t : Fin (horizon b K P J)) : Visit K P J :=
  visit (tick N b t)

lemma located {K P J : ℕ} (N : ℤ) (b : ℕ) (k : Fin K) (s : Fin (2*P)) (u : Fin (stride J)) :
    visitAt N b (date b k s u)=localVisit k s u := by
  simp only [visitAt,date_read,visit,unrank,owner_merge,offset_merge]

def zeroSlot (J : ℕ) : Fin (stride J) := ⟨0,by dsimp [stride];omega⟩

def microSlot {J : ℕ} (j : Fin J) (plus : Bool) : Fin (stride J) :=
  ⟨2*j.val+ (if plus then 1 else 2),by have h:=j.isLt;dsimp [stride];split <;> omega⟩

lemma locateMicro {K P J : ℕ} (N : ℤ) (b : ℕ) (k : Fin K) (s : Fin (2*P)) (j : Fin J) (plus : Bool) :
    visitAt N b (date b k s (microSlot j plus))=.aux k s j plus := by
  rw [located]
  cases plus
  all_goals
    dsimp [microSlot,localVisit]
    congr 1
    · apply Fin.ext
      dsimp
      omega
    · simp

def gateDate {K P : ℕ} (J b : ℕ) (k : Fin K) : Gate P → Fin (horizon b K P J)
  | .pair i fst => date b k (rank i fst) (zeroSlot J)
  | .initial => (slot (P:=pairs P J) b (k,.initial)).1
  | .third => (slot (P:=pairs P J) b (k,.third)).1

def gateTick {K P : ℕ} (k : Fin K) : Gate P → Tick K P
  | .pair i fst => .pair k i fst
  | .initial => .initial k
  | .third => .third k

lemma locateCore {K P : ℕ} (N : ℤ) (J b : ℕ) (k : Fin K) (a : Gate P) :
    visitAt N b (gateDate J b k a)=.old (gateTick k a) := by
  cases a with
  | pair i fst => simp only [gateDate,located,localVisit,zeroSlot,dite_true,rankRow_rank,rankFirst_rank,gateTick]
  | initial =>
    change visit (tick N b ⟨_,_⟩)=Visit.old (.initial k)
    rw [block N k _ (location_lt (P:=pairs P J) .initial),show (location (P:=pairs P J) .initial).1=2*pairs P J from rfl,initial_at]
    rfl
  | third =>
    change visit (tick N b ⟨_,_⟩)=Visit.old (.third k)
    rw [block N k _ (location_lt (P:=pairs P J) .third),show (location (P:=pairs P J) .third).1=2*pairs P J+1 from rfl,third_at]
    rfl

end LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
