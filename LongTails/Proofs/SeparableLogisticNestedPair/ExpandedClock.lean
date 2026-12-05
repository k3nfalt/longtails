import LongTails.Proofs.SeparableLogisticClockAddress

namespace LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock

open SeparableLogisticPivotClock

def stride (J : ℕ) := 2*J+1
def pairs (P J : ℕ) := P*stride J
def horizon (b K P J : ℕ) := length b K (pairs P J)

def rank {P : ℕ} (i : Fin P) (fst : Bool) : Fin (2*P) :=
  ⟨2*i.val+(if fst then 1 else 0),by have := i.isLt;split <;> omega⟩

def rankRow {P : ℕ} (r : Fin (2*P)) : Fin P := ⟨r.val/2,by have := r.isLt;omega⟩
def rankFirst {P : ℕ} (r : Fin (2*P)) := decide (r.val%2=1)

lemma unrank {P : ℕ} (r : Fin (2*P)) : rank (rankRow r) (rankFirst r)=r := by
  apply Fin.ext
  simp only [rank,rankRow,rankFirst,decide_eq_true_eq]
  split <;> omega

lemma rankRow_rank {P : ℕ} (i : Fin P) (fst : Bool) : rankRow (rank i fst)=i := by
  apply Fin.ext
  cases fst <;> simp only [rankRow,rank,Bool.false_eq_true,ite_false,ite_true] <;> omega

lemma rankFirst_rank {P : ℕ} (i : Fin P) (fst : Bool) : rankFirst (rank i fst)=fst := by
  cases fst <;> simp [rankFirst,rank,Nat.mul_comm 2]

def merge {P J : ℕ} (r : Fin (2*P)) (u : Fin (stride J)) : Fin (2*pairs P J) :=
  ⟨r.val*stride J+u.val,by
    have h := Nat.mul_le_mul_right (stride J) (show r.val+1≤2*P from r.isLt)
    rw [Nat.add_mul,Nat.one_mul] at h
    change _ < 2*(P*stride J)
    have := u.isLt; rw [←Nat.mul_assoc];omega⟩

def owner {P J : ℕ} (t : Fin (2*pairs P J)) : Fin (2*P) :=
  ⟨t.val/stride J,by
    apply (Nat.div_lt_iff_lt_mul (by dsimp [stride];omega : 0<stride J)).mpr
    simpa [pairs,Nat.mul_assoc] using t.isLt⟩

def offsetIn {P J : ℕ} (t : Fin (2*pairs P J)) : Fin (stride J) :=
  ⟨t.val%stride J,Nat.mod_lt _ (by dsimp [stride];omega)⟩

lemma merge_inv {P J : ℕ} (t : Fin (2*pairs P J)) :
    merge (owner t) (offsetIn t)=t := by
  apply Fin.ext
  exact (Nat.div_add_mod' _ _)

lemma owner_merge {P J : ℕ} (r : Fin (2*P)) (u : Fin (stride J)) : owner (merge r u)=r := by
  apply Fin.ext
  change (r.val*stride J+u.val)/stride J=r.val
  rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by dsimp [stride];omega),Nat.div_eq_of_lt u.isLt,Nat.zero_add]

lemma offset_merge {P J : ℕ} (r : Fin (2*P)) (u : Fin (stride J)) : offsetIn (merge r u)=u := by
  apply Fin.ext
  change (r.val*stride J+u.val)%stride J=u.val
  rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt u.isLt]

def regularOffset {P : ℕ} (r : Fin (2*P)) := 2*P-1-r.val

lemma regular_lt {P : ℕ} (r : Fin (2*P)) : regularOffset r < width P := by
  dsimp [regularOffset,width];omega

lemma regular_inner {K P : ℕ} (k : Fin K) (r : Fin (2*P)) :
    inner P k (regularOffset r)=.pair k (rankRow r) (rankFirst r) := by
  have h : regularOffset r<2*P := by have := r.isLt;dsimp [regularOffset];omega
  simp only [SeparableLogisticPivotClock.inner,h,dite_true]
  congr 1
  · apply Fin.ext
    dsimp [regularOffset,rankRow]
    have := r.isLt;omega
  · change decide ((2*P-1-r.val)%2=0)=decide (r.val%2=1)
    have eq : (2*P-1-r.val)%2=0 ↔ r.val%2=1 := by have := r.isLt;omega
    simp only [eq]

def date {K P J : ℕ} (b : ℕ) (k : Fin K) (r : Fin (2*P)) (u : Fin (stride J)) :
    Fin (horizon b K P J) :=
  ⟨offset b _ k+regularOffset (merge r u),offset_lt k (regular_lt _)⟩

lemma date_read {K P J : ℕ} (N : ℤ) (b : ℕ) (k : Fin K) (r : Fin (2*P)) (u : Fin (stride J)) :
    let t:=merge r u
    tick N b (date b k r u)=.pair k (rankRow t) (rankFirst t) :=
  (block N k _ (regular_lt _)).trans (regular_inner k _)

lemma order {K P J : ℕ} (b : ℕ) (k : Fin K) (r : Fin (2*P)) (u v : Fin (stride J))
    (h : u.val+1=v.val) : (date b k r v).val+1=(date b k r u).val := by
  have a := (merge r v).isLt
  have a' := (merge r u).isLt
  dsimp only [date,regularOffset,merge] at *
  omega

end LongTails.Proofs.SeparableLogisticNestedPair.ExpandedClock
