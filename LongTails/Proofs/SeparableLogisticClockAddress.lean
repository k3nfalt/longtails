import LongTails.Proofs.SeparableLogisticPivotActions

namespace LongTails.Proofs.SeparableLogisticClockAddress

open SeparableLogisticMixedBurn SeparableLogisticPivotClock SeparableLogisticPivotActions
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticNominalScores (Action)

def stream {K P : ℕ} (N : ℤ) (b : ℕ) (t : ℕ) : Fin 3→Action K P :=
  if h : t<length b K P then word N b ⟨t,h⟩ else fun _ => .half

lemma finite {K P b : ℕ} (N : ℤ) (j : Fin (length b K P)) :
    stream N b (j:ℕ)=word (K:=K) (P:=P) N b j := by simp [stream,j.isLt]

lemma at_block {K P b : ℕ} (N : ℤ) (k : Fin K) (i : ℕ) (hi : i<width P) :
    stream N b (offset b P k+i)=read (K:=K) (P:=P) N (inner P k i) := by
  have h := offset_lt (b:=b) k hi
  simp only [stream,h,dite_true,word,block N k i hi]

lemma split_time {K P b : ℕ} (s : Fin (length b K P)) (late : b<(s:ℕ)) :
    ∃ k : Fin K,∃ i<width P,(s:ℕ)=offset b P k+i := by
  let D := width P
  let h := (s:ℕ)-(b+1)
  have dp : 0<D := by dsimp only [D,width];omega
  have near : h<K*D := by have cap := s.isLt;dsimp only [length] at cap;dsimp only [h,D];omega
  have k0 : h/D<K := (Nat.div_lt_iff_lt_mul dp).mpr near
  have posK : 0<K := (Nat.zero_le _).trans_lt k0
  let k : Fin K := ⟨K-1-h/D,(Nat.sub_le _ _).trans_lt (by omega : K-1<K)⟩
  have e : K-1-(k:ℕ)=h/D := by exact Nat.sub_sub_self (Nat.le_pred_of_lt k0)
  refine ⟨k,h%D,Nat.mod_lt _ dp,?_⟩
  dsimp only [offset];rw [e,Nat.mul_comm]
  have := Nat.div_add_mod h D
  change (s:ℕ)=(b+1)+D*(h/D)+h%D
  dsimp only [h] at *;omega

lemma at_start {K P b : ℕ} (N : ℤ) : stream N b 0=read (K:=K) (P:=P) N .start := by
  have h : 0<length b K P := by dsimp only [length];omega
  simp [stream,h,word,tick]

lemma at_burn {K P b : ℕ} (N : ℤ) (j : ℕ) (hj : j<b) :
    stream N b (j+1)=read (K:=K) (P:=P) N (.burn (((SeparableLogisticShiftedBurn.advance N)^[j]) ⟨-1,1,1⟩)) := by
  have h : j+1<length b K P := by dsimp only [length];omega
  simp only [stream,h,dite_true,word,burning N j hj]

lemma inner_addr {K P : ℕ} (N : ℤ) (k : Fin K) (i : ℕ) (hi : i<width P) (a : Fin 3) :
    (read N (inner P k i) a≠.half) ∧ ∀ j G,read N (inner P k i) a=.pivot j G →
      j=k ∧ location G=(i,a) := by
  unfold SeparableLogisticPivotClock.inner
  split
  next hp =>
    by_cases even : i%2=0
    · simp only [even,decide_true]
      fin_cases a <;> constructor
      all_goals first | (solve | simp [SeparableLogisticPivotActions.read]) | (intro j G h; simp [SeparableLogisticPivotActions.read] at h)
      obtain ⟨rfl,rfl⟩ := h
      simp [location];omega
    · simp only [even,decide_false]
      fin_cases a <;> constructor
      all_goals first | (solve | simp [SeparableLogisticPivotActions.read]) | (intro j G h; simp [SeparableLogisticPivotActions.read] at h)
      obtain ⟨rfl,rfl⟩ := h
      simp [location];omega
  next hp =>
    split
    next eq =>
      subst i
      fin_cases a <;> simp [SeparableLogisticPivotActions.read,location]
    next ne =>
      split
      next eq =>
        subst i
        fin_cases a <;> simp [SeparableLogisticPivotActions.read,location]
      next ne' => fin_cases a <;> simp [SeparableLogisticPivotActions.read]

lemma named {K P b : ℕ} (N : ℤ) (s : Fin (length b K P)) (a : Fin 3) :
    (stream (K:=K) (P:=P) N b s a=.half → (s:ℕ)=0) ∧
    ∀ k G,stream N b s a=.pivot k G → slot b (k,G)=(s,a) := by
  by_cases z : (s:ℕ)=0
  · rw [z,at_start]
    simp [SeparableLogisticPivotActions.read]
  by_cases early : (s:ℕ)≤b
  · obtain ⟨i,I⟩ : ∃ i,(s:ℕ)=i+1 := Nat.exists_eq_succ_of_ne_zero z
    rw [I,at_burn N i (by omega)]
    fin_cases a <;> simp [SeparableLogisticPivotActions.read]
  obtain ⟨k,i,hi,e⟩ := split_time s (by omega)
  rw [e,at_block N k i hi]
  have A := inner_addr N k i hi a
  refine ⟨fun h => (A.1 h).elim,?_⟩
  intro j G hit
  obtain ⟨rfl,loc⟩ := A.2 j G hit
  apply Prod.ext
  · apply Fin.ext
    change offset b P j+(location G).1=(s:ℕ)
    rw [loc,e]
  · change (location G).2=a
    exact congrArg Prod.snd loc

end LongTails.Proofs.SeparableLogisticClockAddress
