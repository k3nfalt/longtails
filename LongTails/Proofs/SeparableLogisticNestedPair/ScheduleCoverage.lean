import LongTails.Proofs.SeparableLogisticNestedPair.HiddenChronology
import LongTails.Proofs.SeparableLogisticNestedPair.BurnCounts

namespace LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock

open SeparableLogisticPivotClock (width offset location slot)
open SeparableLogisticMixedPivots (Gate)
variable {K P J : ℕ}

lemma scheduled {b : ℕ} (s : Fin (horizon b K P J)) (late : b<s.val) :
    (∃k a,s=gateDate J b k a) ∨
    (∃k u j plus,s=date b k u (microSlot j plus)) ∨
    ∃k : Fin K,s.val=Model.resetTime P J b k 2 := by
  obtain ⟨k,i,hi,addr⟩ := SeparableLogisticClockAddress.split_time s late
  by_cases regular : i<2*pairs P J
  · let a : Fin (2*pairs P J) := ⟨2*pairs P J-1-i,by omega⟩
    let st:=owner a
    let u:=offsetIn a
    have eq:s=date b k st u := by
      apply Fin.ext
      change s.val=offset b (pairs P J) k+regularOffset (merge (owner a) (offsetIn a))
      rw [merge_inv,addr]
      dsimp only [regularOffset,a]
      omega
    by_cases zu:u.val=0
    · left
      refine ⟨k,.pair (rankRow st) (rankFirst st),?_⟩
      change s=date b k (rank (rankRow st) (rankFirst st)) (zeroSlot J)
      rw [unrank,eq,show u=zeroSlot J from Fin.ext zu]
    · right;left
      have ub:=u.isLt
      dsimp only [stride] at ub
      let j:Fin J:=⟨(u.val-1)/2,by omega⟩
      let plus:=decide (u.val%2=1)
      refine ⟨k,st,j,plus,?_⟩
      have h:u=microSlot j plus := by
        apply Fin.ext
        by_cases p:u.val%2=1 <;> simp [microSlot,j,plus,p] <;> omega
      rw [eq,h]
  · let j:=i-2*pairs P J
    have eq : i=2*pairs P J+j := by dsimp only [j];omega
    have bound : j<3 := by dsimp only [width] at hi;omega
    have z : s.val=Model.resetTime P J b k j := by rw [addr,eq];rfl
    interval_cases j
    · exact Or.inl ⟨k,.initial,Fin.ext (by simpa [Model.resetTime,gateDate,slot,location] using z)⟩
    · exact Or.inl ⟨k,.third,Fin.ext z⟩
    · exact Or.inr (Or.inr ⟨k,z⟩)

lemma inverseAddress (b : ℕ) (N e : ℤ) (s : Fin (horizon b K P J)) (i : Fin 5) (p : Pivot K P J)
    (hit : mark N e (visitAt N b s) i = .gate p) : sourceAddress b p=(s,i) := by
  by_cases early:s.val≤b
  · by_cases zero:s.val=0
    · simp only [visitAt,SeparableLogisticPivotClock.tick,zero,ite_true,visit] at hit
      fin_cases i <;> contradiction
    · simp only [visitAt,SeparableLogisticPivotClock.tick,zero,ite_false,early,dite_true,visit] at hit
      fin_cases i <;> contradiction
  obtain core|micro|tail := scheduled s (by omega)
  · obtain ⟨k,a,rfl⟩:=core
    rw [locateCore] at hit
    cases a with
    | pair j f =>
      cases f <;> fin_cases i <;> first | contradiction | (cases hit;rfl)
    | initial | third => fin_cases i <;> first | contradiction | (cases hit;rfl)
  · obtain ⟨k,t,j,f,rfl⟩:=micro
    rw [locateMicro] at hit
    cases f <;> fin_cases i <;> first | contradiction | (cases hit;rfl)
  · obtain ⟨k,z⟩:=tail
    have z' : 2*pairs P J+2 < width (pairs P J) := by dsimp [width];omega
    have eq : s=⟨_,SeparableLogisticPivotClock.offset_lt (b:=b) k z'⟩ := Fin.ext z
    have action : visitAt N b s = .old (.hot k) := by
      rw [eq]
      unfold visitAt
      exact congrArg visit ((SeparableLogisticPivotClock.block (b:=b) N k _ z').trans (SeparableLogisticPivotClock.hot_at k))
    rw [action] at hit
    fin_cases i <;> contradiction

end LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
