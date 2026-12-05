import LongTails.Proofs.SeparableLogisticNestedPair.PhysicalPivots
import LongTails.Proofs.SeparableLogisticNestedPair.GramReplay
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedGuards

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
variable {Q : ℝ}
open ExpandedClock
noncomputable section
variable {K P burn : ℕ} {τ δ r c B : ℝ} {N : ℤ} {x : Controls K P τ c Q}

lemma tail_eq (w : Model K P J) (N : ℤ) (burn t : ℕ) (i : Fin 5) :
    tailAt (K:=K) (P:=P) (J:=J) N burn t i=(w.calendarMark N burn t i).tail := by
  by_cases h:t<horizon burn K P J <;> simp [tailAt,Model.calendarMark,h,Mark.tail]

lemma Prepared.proper (D : Prepared x δ r B N burn) (bp : 0<B) (s : Fin (horizon burn K P (sweepLength c)))
    (i : Fin 5) (p : Pivot K P (sweepLength c))
    (marking : (physical δ r N c x).calendarMark N burn s i=.gate p) :
    let w:=physical δ r N c x
    w.weight p=Real.sigmoid (-(B*(readout δ r N c x (w.coefficients N burn s) i+
      thermalError δ r c B (1/Q) N burn x s i))) := by
  intro w
  rw [Model.calendarMark,dite_eq_left s.isLt] at marking
  have adr:=inverseAddress burn N _ s i p marking
  have eq:=D.raw_pivot p
  dsimp only at eq
  rw [adr] at eq
  have fit:=(matched_sigmoid D.S bp D.matched p).symm
  unfold sourceErr at fit
  rw [adr,←eq] at fit
  exact fit

lemma Prepared.thermal (D : Prepared x δ r B N burn) (hot : ThermalResolution.heat Q≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (s : Fin (horizon burn K P (sweepLength c))) (i : Fin 5) :
    |thermalError δ r c B (1/Q) N burn x s i|≤1/Q := by
  have gp:0≤B:=by linarith only [D.S.hot hot,D.S.large]
  have e:=ghost_bound gp (1/Q) (tailAt (K:=K) (P:=P) (J:=sweepLength c) N burn)
    (gram_unit D.S.core D.S.time D.S.size D.S.separated x)
    (fun j i=>readout δ r N c x ((physical δ r N c x).coefficients N burn j) i) s i
  exact (e.trans (D.S.temperature hot _ ((Nat.cast_le.mpr s.isLt.le).trans len))).trans (D.S.drift hot)

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
