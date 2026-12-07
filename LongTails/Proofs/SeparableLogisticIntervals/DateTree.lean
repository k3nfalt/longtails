import LongTails.Proofs.SeparableLogisticIntervals.Labels
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section

def least (A:Finset ℕ):ℕ:=if h:A.Nonempty then A.min' h else 0

def last (A:Finset ℕ):ℕ:=if h:A.Nonempty then A.max' h else 0

lemma least_mem {A:Finset ℕ}(h:A.Nonempty): least A∈A:=by rw [least,dite_eq_left h];exact A.min'_mem h

lemma last_mem {A:Finset ℕ}(h:A.Nonempty): last A∈A:=by rw [last,dite_eq_left h];exact A.max'_mem h

lemma least_le {A:Finset ℕ}{t:ℕ}(h:t∈A):least A≤t:=by
  rw [least,dite_eq_left ⟨t,h⟩];exact A.min'_le t h

lemma le_last {A:Finset ℕ}{t:ℕ}(h:t∈A):t≤last A:=by
  rw [last,dite_eq_left ⟨t,h⟩];exact A.le_max' t h
variable (tag:ℕ→ℕ→Label)

def mark (A:Finset ℕ)(t:ℕ):Option Label:=if t=least A then none else some (tag (least A) t)

def group (A:Finset ℕ)(t:ℕ):Finset ℕ:=A.filter (fun v=>mark tag A v=mark tag A t)

def path (A:Finset ℕ)(t:ℕ):ℕ→Finset ℕ
  | 0=>A
  | i+1=>group tag (path A t i) t

lemma inside {A:Finset ℕ}{t:ℕ}(ht:t∈A)(i:ℕ):t∈path tag A t i:=by
  induction i with
  | zero=>exact ht
  | succ i ih=>simp [path,group,ih]

lemma sub (A:Finset ℕ)(t i:ℕ):path tag A t i⊆A:=by
  induction i with
  | zero=>exact Finset.Subset.rfl
  | succ i ih=>exact (Finset.filter_subset ..).trans ih

lemma sub_step (A:Finset ℕ)(t i:ℕ):path tag A t (i+1)⊆path tag A t i:=Finset.filter_subset ..

def start (A:Finset ℕ)(t i:ℕ):ℕ:=least (path tag A t i)

lemma starts_mono {A:Finset ℕ}{t:ℕ}(ht:t∈A):Monotone (start tag A t):=by
  apply monotone_nat_of_le_succ
  intro i
  exact least_le (sub_step tag A t i (least_mem ⟨t,inside tag ht (i+1)⟩))

lemma starts_le {A:Finset ℕ}{t:ℕ}(ht:t∈A)(i:ℕ):start tag A t i≤t:=least_le (inside tag ht i)

def record (A:Finset ℕ)(t i:ℕ):Option Label:=mark tag (path tag A t i) t

lemma recover {A:Finset ℕ}{t v n:ℕ}(eq:∀i<n,record tag A t i=record tag A v i):
    path tag A t n=path tag A v n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    have prev:=ih (fun i hi=>eq i (by omega))
    have same:=eq n (by omega)
    dsimp only [record] at same
    rw [prev] at same
    simp only [path,group,prev,same]

lemma terminate {A:Finset ℕ}{t:ℕ}(ht:t∈A)(rank:Finset ℕ→ℕ)(n:ℕ)(cap:rank A≤n)
    (decr:∀i,start tag A t i<t → rank (path tag A t (i+1))<rank (path tag A t i)):
    start tag A t n=t:=by
  by_contra ne
  have far:start tag A t n<t:=lt_of_le_of_ne (starts_le tag ht n) ne
  have active i (hi:i≤n):start tag A t i<t:=((starts_mono tag ht) hi).trans_lt far
  have spent(i:ℕ)(hi:i≤n+1):rank (path tag A t i)+i≤n:=by
    induction i with
    | zero=>simpa [path] using cap
    | succ i ih=>
      have pr:=ih (by omega)
      have pay:=decr i (active i (by omega))
      omega
  have:=spent (n+1) le_rfl
  omega

lemma same_date {A:Finset ℕ}{t v n:ℕ}(left:start tag A t n=t)(right:start tag A v n=v)
    (eq:∀i<n,record tag A t i=record tag A v i):t=v:=by
  rw [←left,←right];exact congrArg least (recover tag eq)

lemma groupKey {Rkey:ℕ→ℕ→Label} {A:Finset ℕ}{t z:ℕ}(st:least A<t)(mem:z∈group Rkey A t):
    least A<z ∧ Rkey (least A) z=Rkey (least A) t:=by
  rcases Finset.mem_filter.mp mem with ⟨hz,eq⟩
  have zn:z≠least A:=by intro e;rw [mark,ite_eq_left e,mark,ite_eq_right st.ne'] at eq;contradiction
  exact ⟨lt_of_le_of_ne (least_le hz) zn.symm,by simpa [mark,st.ne',zn] using eq⟩

variable {I:Type*}[DecidableEq I]
def touchedRows (hit:ℕ→Finset I)(A:Finset ℕ):Finset I:=(Finset.Ico (least A) (last A)).biUnion hit
lemma dropRows (hit:ℕ→Finset I)(key:ℕ→ℕ→Label)(dates:Finset ℕ)
    (apart:∀A:Finset I,∀s∈dates,∀r∈dates,∀v∈dates,s<r→ r≤v→key s r=key s v→
      (∀k,s≤k→k<v→hit k⊆A)→(∀i∈A,∃k,r≤k ∧ k<v ∧ i∈hit k)→False)
    {A:Finset ℕ}{t:ℕ}(subset:A⊆dates)(ht:t∈A)(st:least A<t):
    (touchedRows hit (group key A t)).card<(touchedRows hit A).card:=by
  let G:=group key A t
  let s:=least A
  let r:=least G
  let v:=last G
  have tg:t∈G:=Finset.mem_filter.mpr ⟨ht,rfl⟩
  have rg:r∈G:=least_mem ⟨t,tg⟩
  have vg:v∈G:=last_mem ⟨t,tg⟩
  have sm:s∈A:=least_mem ⟨t,ht⟩
  have grp (z:ℕ)(mem:z∈G):s<z ∧ key s z=key s t:=groupKey st mem
  have vA:v∈A:=(Finset.filter_subset ..) vg
  have rv:r≤v:=least_le vg
  have sr:= (grp _ rg).1
  have whole k (sk:s≤k)(kv:k<v):hit k⊆touchedRows hit A:=by
    intro i hi;exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_Ico.mpr ⟨sk,kv.trans_le (le_last vA)⟩,hi⟩
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    obtain ⟨k,hk,z⟩:=Finset.mem_biUnion.mp hi
    have ord:=Finset.mem_Ico.mp hk
    exact whole k (sr.le.trans ord.1) ord.2 z
  · intro eq
    exact apart _ s (subset sm) r (subset ((Finset.filter_subset ..) rg)) v (subset vA) sr rv
      ((grp _ rg).2.trans (grp _ vg).2.symm) whole (fun i hi=>by
        rw [←eq] at hi
        obtain ⟨k,hk,z⟩:=Finset.mem_biUnion.mp hi
        exact ⟨k,(Finset.mem_Ico.mp hk).1,(Finset.mem_Ico.mp hk).2,z⟩)
end
end LongTails.Proofs.SeparableLogisticIntervals
