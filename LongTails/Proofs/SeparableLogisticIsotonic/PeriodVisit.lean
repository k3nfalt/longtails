import LongTails.Proofs.SeparableLogisticIsotonic.PeriodOrbit
namespace LogisticRenewal.Period.Table
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period.Clock
open scoped RealInnerProductSpace
variable {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] {n m:ℕ} (A:Table E F n m)
def optionAt (m j:ℕ):Option (Fin m):=if h:j<m then some ⟨j,h⟩ else none
def arrival (j:ℕ):Spatial E F n m:=A.entrance j (optionAt m j)
lemma local_site (j:Fin m) (t:Fin (ends n A.select m)) (h:block n A.select t=j)
    (fp:∀i,0<A.f i) (idx:A.first.val=0)
    (evo:∀i:Fin n,A.innerPos (i.val+1)=A.innerPos i+A.f i • A.ins i):
    A.site j (phase n A.select t)-A.site j (A.start (some j))=
      A.partialSum t-A.partialSum (ends n A.select j):=by
  obtain ⟨u,v⟩:=locate n A.select t
  rw [h] at u v
  cases sel:A.select j with
  | false=>
    have w:width n A.select j=0:=by simp [width_eq,sel]
    have k0:off n A.select t=0:=by omega
    have ph:phase n A.select t=none:=by unfold phase;split;rename_i q;rw [h,w] at q;omega;rfl
    rw [ph,start];simp [sel,show t.val=ends n A.select j by omega]
  | true=>
    have w:width n A.select j=n:=by simp [width_eq,sel]
    have eq:(if hi:off n A.select t<n then some (⟨off n A.select t,hi⟩:Fin n) else none)=phase n A.select t:=by
      dsimp only [phase];split_ifs <;> first | rfl | (exfalso;simp_all <;> omega)
    have est:=A.fraction j sel fp evo idx (off n A.select t) (by omega)
    rwa [eq,u] at est

lemma across (j:Fin m) (fp:∀i,0<A.f i) (ap:∀j,0<A.a j) (idx:A.first.val=0) (zero:A.innerPos 0=0)
    (innerStep:∀i:Fin n,A.innerPos (i.val+1)=A.innerPos i+A.f i • A.ins i)
    (outerStep:∀j:Fin m,A.outerPos (j.val+1)=A.outerPos j+A.out j):
    A.arrival (j.val+1)-A.arrival j=A.partialSum (ends n A.select (j.val+1))-A.partialSum (ends n A.select j):=by
  let t:Fin (ends n A.select m):=outerTime A.select j
  have bl:block n A.select t=j:=(inverse n A.select j _ le_rfl).1
  have ph:phase n A.select t=none:=decode_outer n A.select j
  have rr:row A.select t=.inr j:=(outer_unique A.select t j).mpr rfl
  have ts:=A.local_site j t bl fp idx innerStep
  rw [ph,A.site_entrance j zero idx] at ts
  have add:=A.outer_advance j (ap j) zero (outerStep j)
  have step:=A.prefix_next t
  rw [rr] at step
  have start:optionAt m j=some j:=by simp [optionAt,j.isLt]
  change A.entrance (j.val+1) (next j)-A.entrance j (optionAt m j)=_
  rw [start,add]
  change _=A.partialSum (t.val+1)-A.partialSum (ends n A.select j)
  rw [step]
  change A.site j none + A.a j • A.outVec j-_=(_+A.a j • A.outVec j)-_
  rw [←sub_eq_zero] at ts ⊢;linear_combination (norm := abel) ts

lemma trajectory (t:Fin (ends n A.select m)) (fp:∀i,0<A.f i) (ap:∀j,0<A.a j) (idx:A.first.val=0) (zero:A.innerPos 0=0)
    (innerStep:∀i:Fin n,A.innerPos (i.val+1)=A.innerPos i+A.f i • A.ins i)
    (outerStep:∀j:Fin m,A.outerPos (j.val+1)=A.outerPos j+A.out j):
    A.site (block n A.select t) (phase n A.select t)=A.arrival 0+A.partialSum t:=by
  have all (k:ℕ) (km:k≤m) : A.arrival k=A.arrival 0+A.partialSum (ends n A.select k):=by
    induction k with
    | zero=>simp [ends,partialSum]
    | succ k ih=>
      have d:=A.across ⟨k,by omega⟩ fp ap idx zero innerStep outerStep
      change A.arrival (k+1)-A.arrival k=A.partialSum _-A.partialSum _ at d
      rw [ih (by omega)] at d
      rw [←sub_eq_zero] at d ⊢;linear_combination (norm := abel) d
  let j:=block n A.select t
  have ts:=A.local_site j t rfl fp idx innerStep
  rw [A.site_entrance _ zero idx] at ts
  have g:A.arrival j=A.entrance j (some j):=by simp [arrival,optionAt,j.isLt]
  rw [←g,all j j.isLt.le] at ts
  rw [←sub_eq_zero] at ts ⊢;linear_combination (norm := abel) ts
end
end LogisticRenewal.Period.Table
