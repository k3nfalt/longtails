import LongTails.Proofs.SeparableLogisticShiftedBurn
import LongTails.Proofs.SeparableLogisticMixedPivots

namespace LongTails.Proofs.SeparableLogisticPivotClock

open SeparableLogisticMixedBurn
open SeparableLogisticMixedPivots (Gate)

inductive Tick (K P : ℕ)
  | start
  | burn (x : State)
  | pair (k : Fin K) (i : Fin P) (first : Bool)
  | initial (k : Fin K)
  | third (k : Fin K)
  | hot (k : Fin K)
deriving DecidableEq

def width (P : ℕ) := 2*P+3
def length (b K P : ℕ) := (b+1)+K*width P
def offset {K : ℕ} (b P : ℕ) (k : Fin K) := (b+1)+(K-1-(k:ℕ))*width P

def location {P : ℕ} : Gate P → ℕ × Fin 3
  | .initial => (2*P,0)
  | .third => (2*P+1,2)
  | .pair i first => (2*(P-1-(i:ℕ))+(if first then 0 else 1),if first then 0 else 1)

lemma location_lt {P : ℕ} (G : Gate P) : (location G).1<width P := by
  cases G with
  | initial => dsimp only [location,width];omega
  | third => dsimp only [location,width];omega
  | pair i first => cases first <;> simp [location,width] <;> omega

lemma offset_lt {K P b : ℕ} (k : Fin K) {i : ℕ} (hi : i<width P) :
    offset b P k+i<length b K P := by
  have h : K-1-(k:ℕ)+1≤K := by omega
  have a := Nat.mul_le_mul_right (width P) h
  rw [Nat.add_mul,Nat.one_mul] at a
  dsimp only [offset,length];omega

def slot {K P : ℕ} (b : ℕ) (g : Fin K×Gate P) : Fin (length b K P)×Fin 3 :=
  (⟨offset b P g.1+(location g.2).1,offset_lt g.1 (location_lt g.2)⟩,(location g.2).2)

def inner {K : ℕ} (P : ℕ) (k : Fin K) (i : ℕ) : Tick K P :=
  if h : i<2*P then .pair k ⟨P-1-i/2,by omega⟩ (decide (i%2=0))
  else if i=2*P then .initial k else if i=2*P+1 then .third k else .hot k

def tick {K P : ℕ} (N : ℤ) (b : ℕ) (j : Fin (length b K P)) : Tick K P :=
  if (j:ℕ)=0 then .start else
  if hj : (j:ℕ)≤b then .burn ((SeparableLogisticShiftedBurn.advance N)^[((j:ℕ)-1)] ⟨-1,1,1⟩)
  else
    let i := (j:ℕ)-(b+1)
    let k := K-1-i/width P
    have h : i<K*width P := by have h := j.isLt;dsimp only [length] at h;dsimp only [i];omega
    have hK : i/width P<K := (Nat.div_lt_iff_lt_mul (show 0<width P by dsimp only [width];omega)).mpr h
    inner P ⟨k,by have hk : 0<K := (Nat.zero_le _).trans_lt hK;exact (Nat.sub_le _ _).trans_lt (show K-1<K by omega)⟩ (i%width P)

lemma block {K P b : ℕ} (N : ℤ) (k : Fin K) (i : ℕ) (hi : i<width P) :
    tick N b (⟨offset b P k+i,offset_lt k hi⟩ : Fin (length b K P))=inner P k i := by
  let D := width P
  let q := K-1-(k:ℕ)
  have dp : 0<D := by dsimp only [D,width];omega
  have f : offset b P k+i-(b+1)=i+D*q := by dsimp only [offset,D,q];rw [Nat.mul_comm (K-1-(k:ℕ))];omega
  have div : (i+D*q)/D=q := by rw [Nat.add_mul_div_left _ _ dp,Nat.div_eq_of_lt hi,Nat.zero_add]
  have rem : (i+D*q)%D=i := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (show i<D from hi)]
  have a : b<offset b P k+i := by dsimp only [offset];omega
  simp only [tick,show ¬offset b P k+i=0 by omega,ite_false,show ¬offset b P k+i≤b by omega,dite_false]
  change inner P ⟨K-1-(offset b P k+i-(b+1))/D,_⟩ ((offset b P k+i-(b+1))%D)=_
  simp only [f,rem,div]
  congr 1
  apply Fin.ext
  dsimp only [q]
  omega

lemma pair_at {K P : ℕ} (k : Fin K) (i : Fin P) (first : Bool) :
    inner P k (location (.pair i first)).1=.pair k i first := by
  cases first <;> simp [location,inner,show 2*(P-1-(i:ℕ))+1<2*P by omega,
    show 2*(P-1-(i:ℕ))<2*P by omega] <;> congr 1 <;> omega

lemma initial_at {K P : ℕ} (k : Fin K) : inner P k (2*P)=.initial k := by simp [inner]
lemma third_at {K P : ℕ} (k : Fin K) : inner P k (2*P+1)=.third k := by simp [inner]
lemma hot_at {K P : ℕ} (k : Fin K) : inner P k (2*P+2)=.hot k := by simp [inner]

end LongTails.Proofs.SeparableLogisticPivotClock
