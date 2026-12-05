import LongTails.Proofs.SeparableLogisticNestedPair.FiveCalendar
import LongTails.Proofs.SeparableLogisticNestedPair.ClockCompression

namespace LongTails.Proofs.SeparableLogisticNestedPair.Model
open SeparableLogisticPivotClock
open SeparableLogisticPivotActions (read)
open SeparableLogisticClockAddress (stream)
open SeparableLogisticNominalScores (Action)
open ExpandedClock
noncomputable section
variable {K P J : ℕ}

def compressedCounts (w : Model K P J) (N:ℤ) (b:ℕ) : ℕ→Fin 3→ℝ
  | 0 => 0
  | t+1 => fun i=>compressedCounts w N b t i+
    SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source (stream N b t i)

private lemma oldMark (w : Model K P J) (N e:ℤ) (x:Tick K P) (i:Fin 3) :
    w.amount (mark (J:=J) N e (.old x) (i.castLE (by decide)))=
      SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source (read N x i) := by
  have a (u:Action K P) : w.amount (.ofCore u)=SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source u :=by
    cases u <;> rfl
  convert a (read N x i) using 2
  fin_cases i <;> rfl

private lemma auxMark (w : Model K P J) (N e:ℤ) (k:Fin K) (s:Fin (2*P)) (j:Fin J)
    (plus:Bool) (i:Fin 3) : w.amount (mark N e (.aux k s j plus) (i.castLE (by decide)))=0 := by
  fin_cases i <;> rfl

lemma projected (w : Model K P J) (N:ℤ) (b t:ℕ) (ht:t≤horizon b K P J) (i:Fin 3) :
    w.coefficients N b t (i.castLE (by decide))=w.compressedCounts N b (compress b P J t) i := by
  induction t with
  | zero => simp [compress,coefficients,compressedCounts]
  | succ t ih =>
    have h:t<horizon b K P J:=ht
    let s:Fin (horizon b K P J):=⟨t,h⟩
    obtain ⟨old,rec⟩:=compression N b s
    simp only [coefficients]
    rw [ih (Nat.le_of_lt h),calendarMark,dite_eq_left h]
    change w.compressedCounts N b (compress b P J t) i+
      w.amount (mark N (ModularRead.excess N (t-1)) (visitAt N b s) (i.castLE _))=_
    cases eq:visitAt N b s with
    | old x =>
      rw [eq] at rec
      obtain ⟨tickeq,next⟩:=rec
      change compress b P J (t+1)=compress b P J t+1 at next
      rw [next,compressedCounts,oldMark]
      change compress b P J t < length b K P at old
      change tick N b ⟨compress b P J t,old⟩=x at tickeq
      simp only [stream,dite_eq_left old,SeparableLogisticPivotActions.word,tickeq]
    | aux k r j side =>
      rw [eq] at rec
      change compress b P J (t+1)=compress b P J t at rec
      rw [rec,auxMark,add_zero]

lemma projected_regular (w : Model K P J) (N:ℤ) (b:ℕ) (k:Fin K) (r:Fin (2*P)) (u:Fin (stride J)) (i:Fin 3) :
    w.coefficients N b (date b k r u) (i.castLE (by decide))=
      w.compressedCounts N b (offset b P k+regularOffset r) i := by
  rw [projected _ _ _ _ (date b k r u).isLt.le,compress_date]

lemma projected_end (w : Model K P J) (N:ℤ) (b:ℕ) (i:Fin 3) :
    w.coefficients N b (horizon b K P J) (i.castLE (by decide))=
      w.compressedCounts N b (length b K P) i := by rw [projected _ _ _ _ le_rfl,compress_horizon]

private lemma compressed_read (w : Model K P J) (N:ℤ) (b t:ℕ) (ht:t≤length b K P)
    (G:Fin 3→Fin 3→ℝ) (i:Fin 3) :
    (∑ j,w.compressedCounts N b t j*G j i)=SeparableLogisticClippedResidual.error G
      (fun (s:Fin (length b K P)) j=>SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source (stream N b s j)) t i := by
  induction t with
  | zero=>simp [compressedCounts,SeparableLogisticClippedResidual.error]
  | succ t ih=>
    let s:Fin (length b K P):=⟨t,ht⟩
    exact (by
      simp only [compressedCounts,add_mul,Finset.sum_add_distrib,ih (Nat.le_of_lt ht)]
      exact (SeparableLogisticClippedResidual.error_step G _ s i).symm)

lemma projected_read (w : Model K P J) (N:ℤ) (b:ℕ) (s:Fin (horizon b K P J))
    (G:Fin 3→Fin 3→ℝ) (i:Fin 3) :
    (∑ j,w.coefficients N b s (j.castLE (by decide))*G j i)=SeparableLogisticClippedResidual.error G
      (fun (t:Fin (length b K P)) j=>SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source (stream N b t j))
      (compress b P J s) i := by
  simp only [projected _ _ _ _ s.isLt.le]
  obtain ⟨lt,_⟩:=compression N b s
  exact compressed_read _ _ _ _ lt.le G i

lemma projected_core (w : Model K P J) (N:ℤ) (b:ℕ) (s:Fin (horizon b K P J)) (i:Fin 3) :
    FiveGram.coreReads (SeparableLogisticShiftedScale.frame w.δ w.r w.gates.source.β w.gates.source.κ)
      (w.coefficients N b s) (i.castLE (by decide)) =
    SeparableLogisticClippedResidual.error (SeparableLogisticNominalScores.matrix w.δ w.r w.gates.source)
      (fun (t:Fin (length b K P)) j=>SeparableLogisticNominalScores.amount w.δ w.r w.a w.gates.source (stream N b t j))
      (compress b P J s) i := by
  rw [←projected_read]
  fin_cases i <;> simp [FiveGram.coreReads,SeparableLogisticNominalScores.matrix,SeparableLogisticMixedRows.gram,Fin.sum_univ_succ] <;> ring

lemma projected_guard (w : Model K P J) {N:ℤ} {b:ℕ} {m d:ℝ} {out:SeparableLogisticMixedEpoch.State}
    (run:SeparableLogisticGuardedRun.Run w.gates.source w.δ w.r w.a m d (stream N b) 0
      (length b K P) ⟨0,0,0⟩ out) (s:Fin (horizon b K P J)) (i:Fin 3) :
    SeparableLogisticGuardedRun.guard w.gates.source d
      (FiveGram.coreReads (SeparableLogisticShiftedScale.frame w.δ w.r w.gates.source.β w.gates.source.κ)
        (w.coefficients N b s) (i.castLE (by decide))) (stream N b (compress b P J s) i) := by
  obtain ⟨lt,_⟩:=compression N b s
  rw [projected_core]
  exact (SeparableLogisticGuardedRun.certify run ⟨_,lt⟩).1 i


end
end LongTails.Proofs.SeparableLogisticNestedPair.Model
