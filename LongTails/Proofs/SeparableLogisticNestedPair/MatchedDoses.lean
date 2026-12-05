import LongTails.Proofs.SeparableLogisticNestedPair.PhysicalPivots
import LongTails.Proofs.SeparableLogisticNestedPair.GramReplay
import LongTails.Proofs.SeparableLogisticNestedPair.MatchedGuards

namespace LongTails.Proofs.SeparableLogisticNestedPair.Shooting
open ExpandedClock
noncomputable section
variable {K P burn : ℕ} {τ δ r c B : ℝ} {N : ℤ} {x : Controls K P τ c}

lemma tail_eq (w : Model K P J) (N : ℤ) (burn t : ℕ) (i : Fin 5) :
    tailAt (K:=K) (P:=P) (J:=J) N burn t i=(w.calendarMark N burn t i).tail := by
  by_cases h:t<horizon burn K P J <;> simp [tailAt,Model.calendarMark,h,Mark.tail]

lemma Prepared.proper (D : Prepared x δ r B N burn) (bp : 0<B) (s : Fin (horizon burn K P (sweepLength c)))
    (i : Fin 5) (p : Pivot K P (sweepLength c))
    (marking : (physical δ r N c x).calendarMark N burn s i=.gate p) :
    let w:=physical δ r N c x
    w.weight p=Real.sigmoid (-(B*(readout δ r N c x (w.coefficients N burn s) i+
      thermalError δ r c B (1/c^6) N burn x s i))) := by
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

lemma Prepared.thermal (D : Prepared x δ r B N burn) (hot : c^16≤B)
    (len : (horizon burn K P (sweepLength c):ℝ)≤c^4) (s : Fin (horizon burn K P (sweepLength c))) (i : Fin 5) :
    |thermalError δ r c B (1/c^6) N burn x s i|≤1/c^6 := by
  have cp : 1≤c:=by linarith only [D.S.cap]
  have gp:0≤B:=(pow_nonneg (by linarith : 0≤c) 16).trans hot
  have e:=ghost_bound gp (1/c^6) (tailAt (K:=K) (P:=P) (J:=sweepLength c) N burn)
    (gram_unit D.S.core D.S.time D.S.size D.S.separated x)
    (fun j i=>readout δ r N c x ((physical δ r N c x).coefficients N burn j) i) s i
  apply (e.trans (thermal_scale (by linarith only [D.S.cap]) hot ((Nat.cast_le.mpr s.isLt.le).trans len))).trans
  apply one_div_le_one_div_of_le (pow_pos (by linarith) _)
  linarith only [pow_le_pow_right₀ cp (show 6≤16 by decide),hot,gp]

end
end LongTails.Proofs.SeparableLogisticNestedPair.Shooting
