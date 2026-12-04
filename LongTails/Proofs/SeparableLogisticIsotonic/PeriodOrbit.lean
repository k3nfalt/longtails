import LongTails.Proofs.SeparableLogisticIsotonic.PeriodIndex
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodWarm
namespace LogisticRenewal.Period.Table
noncomputable section
open LogisticRenewal.Motif
open LogisticRenewal.Period.Clock
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ}
variable (A:Table E F n m)
def vec:Fin n⊕Fin m→Spatial E F n m:=Sum.elim A.finVec A.outVec
def dose:Fin n⊕Fin m→ℝ:=Sum.elim A.f A.a
def partialSum (s:ℕ):Spatial E F n m:=∑t:Fin (ends n A.select m),
  if t.val<s then A.dose (row A.select t) • A.vec (row A.select t) else 0
lemma prefix_next (t:Fin (ends n A.select m)):
    A.partialSum (t.val+1)=A.partialSum t+A.dose (row A.select t) • A.vec (row A.select t):=by
  unfold partialSum
  let v (i:Fin (ends n A.select m)):=A.dose (row A.select i) • A.vec (row A.select i)
  have one (i:Fin (ends n A.select m)): (if i.val<t.val+1 then v i else 0)=
      (if i.val<t.val then v i else 0)+(if i=t then v t else 0):=by
    by_cases h:i=t
    · subst i;simp
    · have eq:i.val≠t.val:=fun k=>h (Fin.ext k)
      by_cases l:i.val<t.val <;> simp [h,l,show (i.val<t.val+1)↔i.val<t.val by omega]
  change (∑i,if i.val<t.val+1 then v i else 0)=_
  simp_rw [one];rw [Finset.sum_add_distrib];simp [v]
lemma fraction (j:Fin m) (s:A.select j=true) (fp:∀i,0<A.f i)
    (evo:∀i:Fin n,A.innerPos (i.val+1)=A.innerPos i+A.f i • A.ins i)
    (idx:A.first.val=0):
    ∀k≤n,(A.site j (if h:k<n then some (⟨k,h⟩:Fin n) else none))-
        (A.site j (A.start (some j)))=A.partialSum (ends n A.select j+k)-A.partialSum (ends n A.select j):=by
  intro k;induction k with
  | zero=>intro _;simp [start,s,show 0<n by have h:=A.first.isLt;omega,show (⟨0,by omega⟩:Fin n)=A.first by exact Fin.ext idx.symm]
  | succ k ih=>
    intro hk;let i:Fin n:=⟨k,by omega⟩;let t:Fin (ends n A.select m):=tick n A.select j k (by rw [width_eq,s];exact (show k≤n by omega))
    have decode:=decode_fine A.select j s i
    have hit:row A.select t=.inl i:=by change (match phase n A.select t with | some x=>Sum.inl x|none=>Sum.inr _) = _;rw [show phase n A.select t=some i from decode]
    have step:=A.prefix_next t
    change A.partialSum (ends n A.select j+k+1)=A.partialSum (ends n A.select j+k)+_ at step
    rw [hit] at step
    have last:=A.fine_advance j s i (fp _) (evo _)
    have old:=ih (by omega)
    rw [dite_eq_left (show k<n by omega)] at old
    change
      A.site j (next i)-A.site j (A.start (some j)) = A.partialSum (ends n A.select j+(k+1))-A.partialSum (ends n A.select j)
    rw [last,←Nat.add_assoc,step]
    change A.site j (some i)-_=_ at old
    change A.site j (some i)+A.f i • A.finVec i-_ = _+A.f i • A.finVec i-_
    rw [←sub_eq_zero] at old ⊢;linear_combination (norm := abel) old
end
end LogisticRenewal.Period.Table
