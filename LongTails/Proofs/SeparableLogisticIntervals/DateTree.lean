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
end
end LongTails.Proofs.SeparableLogisticIntervals
