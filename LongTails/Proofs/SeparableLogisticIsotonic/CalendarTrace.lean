import LongTails.Proofs.SeparableLogisticIsotonic.CalendarProduct

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open CalendarProduct LogisticRenewal.Motif
open scoped RealInnerProductSpace
variable {I J E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure Trace (I E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  length : ℕ
  event : ℕ → I
  row : I → E
  dose : I → ℝ
  threshold : I → ℝ
  pos : ℕ → E
  axis : E
  last : I
  gap : ℝ
  slack : ℝ
  nonempty : 0 < length
  origin : pos 0 = 0
  positive : ∀ i, 0 < dose i
  sep : ∀ i, ⟪axis,row i⟫ = 1
  endEvent : ∀ k < length, event k = last ↔ k+1=length
  move : ∀ k < length, pos (k+1) = pos k + dose (event k) • row (event k)
  active : ∀ k < length, ⟪pos k,row (event k)⟫ = threshold (event k)
  inactive : ∀ k < length, ∀ i, i ≠ event k → gap ≤ ⟪pos k,row i⟫-threshold i
  post : ∀ i, gap ≤ ⟪pos length,row i⟫-threshold i
  terminal : ∀ k < length, slack ≤ ⟪pos length-pos k,pos length⟫

def progress (A : Trace I E) (k : ℕ) := ⟪A.pos k,A.axis⟫

lemma total (A : Trace I E) {k : ℕ} (bound : k ≤ A.length) :
    progress A k = ∑ t ∈ Finset.range k, A.dose (A.event t) := by
  induction k with
  | zero => simp [progress,A.origin]
  | succ k ih =>
    have small : k < A.length := by omega
    rw [Finset.sum_range_succ,←ih small.le,progress,progress,A.move _ small,inner_add_left,
      real_inner_smul_left,real_inner_comm A.axis (A.row (A.event k)),A.sep,mul_one]

lemma extent (A : Trace I E) {k : ℕ} (bound : k ≤ A.length) :
    0 ≤ progress A k ∧ progress A k ≤ progress A A.length := by
  rw [total A bound,total A le_rfl]
  exact ⟨Finset.sum_nonneg (fun i _ => (A.positive _).le),
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono bound) (fun i _ _ => (A.positive _).le)⟩

structure Room (A : Trace I E) (B : Trace J F) (ell G : ℝ) : Prop where
  shift : 0 ≤ ell
  gapNonneg : 0 ≤ G
  innerGap : G ≤ A.gap
  terminalBias : ∀ i, G ≤ ell-A.threshold i
  square : ell * ⟪A.axis,A.pos A.length⟫ ≤ ⟪A.pos A.length,A.pos A.length⟫
  positive : ∀ j, ∀ s ∈ ({0,ell} : Set ℝ), 0 < mass A.axis (A.pos A.length) (B.dose j) s
  cold : ∀ j, ∀ s ∈ ({0,ell} : Set ℝ), G * mass A.axis (A.pos A.length) (B.dose j) s ≤ B.dose j * B.gap
  pending : ∀ j, ∀ s ∈ ({0,ell} : Set ℝ), G * mass A.axis (A.pos A.length) (B.dose j) s ≤ A.slack-ell*progress A A.length

variable [DecidableEq J]
def pitch (B : Trace J F) (ell : ℝ) (j : J) := if j=B.last then ell else 0

lemma pitch_mem (B : Trace J F) (ell : ℝ) (j : J) : pitch B ell j ∈ ({0,ell} : Set ℝ) := by
  unfold pitch; split <;> simp

def event (A : Trace I E) (B : Trace J F) (k : ℕ) : I ⊕ J :=
  if k % (A.length+1)<A.length then Sum.inl (A.event (k % (A.length+1)))
  else Sum.inr (B.event (k / (A.length+1)))

def point (A : Trace I E) (B : Trace J F) (ell : ℝ) (k : ℕ) : WithLp 2 (E×F) :=
  if k=(A.length+1)*B.length then combine (ell • A.axis) (B.pos B.length)
  else combine (A.pos (k%(A.length+1))) (B.pos (k/(A.length+1)))

def feature (A : Trace I E) (B : Trace J F) (ell : ℝ) : I ⊕ J → WithLp 2 (E×F) :=
  Sum.elim (fun i => combine (A.row i) 0)
    (fun j => macroRow A.axis (A.pos A.length) (B.row j) (B.dose j) (pitch B ell j))

def pulse (A : Trace I E) (B : Trace J F) (ell : ℝ) : I ⊕ J → ℝ :=
  Sum.elim A.dose (fun j => mass A.axis (A.pos A.length) (B.dose j) (pitch B ell j))

def threshold (A : Trace I E) (B : Trace J F) (ell : ℝ) : I ⊕ J → ℝ :=
  Sum.elim A.threshold (fun j => cut A.axis (A.pos A.length) (B.dose j) (pitch B ell j) (B.threshold j))

lemma index {T k : ℕ} :
    (k+1)%(T+1) = (if k%(T+1)=T then 0 else k%(T+1)+1) ∧
    (k+1)/(T+1) = (if k%(T+1)=T then k/(T+1)+1 else k/(T+1)) := by
  have m : k%(T+1)<T+1 := Nat.mod_lt k (Nat.zero_lt_succ T)
  have rep := Nat.mod_add_div k (T+1)
  split_ifs with h
  · have eq : k+1=(T+1)*(k/(T+1)+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    simp [eq]
  · have eq : k+1=(k%(T+1)+1)+(T+1)*(k/(T+1)) := by omega
    have small : k%(T+1)+1<T+1 := by omega
    simp [eq,Nat.mod_eq_of_lt small,Nat.add_mul_div_left _ _ (Nat.zero_lt_succ T),Nat.div_eq_of_lt small]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
