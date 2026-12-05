import LongTails.Proofs.SeparableLogisticNestedPair.PostBurnAddress
import LongTails.Proofs.SeparableLogisticNestedPair.ShootingScales
import LongTails.Proofs.SeparableLogisticNestedPair.GramReplay

namespace LongTails.Proofs.SeparableLogisticNestedPair
open ExpandedClock
open SeparableLogisticPivotClock (Tick)
noncomputable section
variable {K P J : ℕ}

private lemma designated (N e : ℤ) (X : Visit K P J) :
    ∃i,mark N e X i=.half ∨ (∃p,mark N e X i=.gate p) ∨ mark N e X i=.sat true := by
  cases X with
  | aux k s j side =>
    cases side
    · exact ⟨4,Or.inr (Or.inl ⟨_,rfl⟩)⟩
    · exact ⟨3,Or.inr (Or.inl ⟨_,rfl⟩)⟩
  | old y =>
    cases y with
    | start => exact ⟨0,Or.inl rfl⟩
    | burn y =>
      by_cases t:y.t=1
      · refine ⟨2,Or.inr (Or.inr ?_)⟩
        simp [mark,SeparableLogisticPivotActions.read,Mark.ofCore,t]
      · refine ⟨0,Or.inr (Or.inr ?_)⟩
        simp [mark,SeparableLogisticPivotActions.read,Mark.ofCore,t]
    | pair k j side =>
      cases side
      · exact ⟨1,Or.inr (Or.inl ⟨_,rfl⟩)⟩
      · exact ⟨0,Or.inr (Or.inl ⟨_,rfl⟩)⟩
    | initial k => exact ⟨0,Or.inr (Or.inl ⟨_,rfl⟩)⟩
    | third k => exact ⟨2,Or.inr (Or.inl ⟨_,rfl⟩)⟩
    | hot k => exact ⟨0,Or.inr (Or.inr rfl)⟩

lemma activeMark (w : Model K P J) (N : ℤ) (b : ℕ) (s : Fin (horizon b K P J)) :
    ∃i,w.calendarMark N b s i=.half ∨ (∃p,w.calendarMark N b s i=.gate p) ∨ w.calendarMark N b s i=.sat true := by
  simpa only [Model.calendarMark,dite_eq_left s.isLt] using designated N (Startup.excess N (s.val-1)) (visitAt N b s)

private lemma half_visit (N e : ℤ) (X : Visit K P J) (i : Fin 5)
    (h : mark N e X i=.half) : X=.old .start := by
  cases X with
  | aux k s j side => cases side <;> fin_cases i <;> contradiction
  | old y =>
    cases y with
    | start => rfl
    | burn y => fin_cases i <;> contradiction
    | initial k | third k | hot k => fin_cases i <;> contradiction
    | pair k j side => cases side <;> fin_cases i <;> contradiction

lemma half_zero (w : Model K P J) (N : ℤ) (b : ℕ) (s : Fin (horizon b K P J)) (i : Fin 5)
    (h : w.calendarMark N b s i=.half) : s.val=0 := by
  have hz := half_visit N (Startup.excess N (s.val-1)) (visitAt N b s) i
    (by simpa only [Model.calendarMark,dite_eq_left s.isLt] using h)
  by_contra ne
  by_cases early:s.val≤b
  · simp [visitAt,SeparableLogisticPivotClock.tick,ne,early,visit] at hz
  · have pp := (post_action N b s (by omega)).1
    rw [hz] at pp
    exact pp

namespace Shooting
variable {δ r c B τ ε : ℝ} {N : ℤ} {b : ℕ} {x : Controls K P τ c}

lemma hot_witness (S : Scales δ r N c τ P K) (bp : 0≤B) (acc : ε*c^20≤1)
    (t : Fin (horizon b K P (sweepLength c))) (z : Fin 5→ℝ)
    (proper : ∀i,tailAt (K:=K) (P:=P) (J:=sweepLength c) N b t i=none →
      (physical δ r N c x).amount ((physical δ r N c x).calendarMark N b t i)=Real.sigmoid (-(B*z i)))
    (sat : ∀i,tailAt (K:=K) (P:=P) (J:=sweepLength c) N b t i=some true → z i≤ -(1/c^6)) :
    ∃i,5*ε<Real.sigmoid (-(B*z i)) := by
  let w:=physical δ r N c x
  have cp:0<c:=by linarith only [S.cap]
  have one:1≤c:=by linarith only [S.cap]
  have k16:5<c^16:=(by linarith only [S.cap] : 5<c).trans_le (by simpa using pow_le_pow_right₀ one (show 1≤16 by decide))
  have k4:2≤c^4:=(by linarith only [S.cap] : 2≤c).trans (by simpa using pow_le_pow_right₀ one (show 1≤4 by decide))
  have gap:5*ε<1/c^4:=by
    have ev:= (le_div_iff₀ (pow_pos cp 20)).mpr acc
    refine (mul_le_mul_of_nonneg_left ev (by norm_num : (0:ℝ)≤5)).trans_lt ?_
    rw [mul_one_div,div_lt_div_iff₀ (pow_pos cp 20) (pow_pos cp 4)]
    have e:=mul_lt_mul_of_pos_right k16 (pow_pos cp 4)
    linarith only [show 5*c^4<c^20 by convert e using 1; ring]
  have half:=gap.trans_le (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<2) k4)
  have tag (i : Fin 5) : tailAt (K:=K) (P:=P) (J:=sweepLength c) N b t i=(w.calendarMark N b t i).tail := by
    simp only [tailAt,Model.calendarMark,dite_eq_left t.isLt]
  obtain ⟨i,hh|⟨p,hp⟩|hs⟩:=activeMark w N b t
  refine ⟨i,?_⟩
  · have E:=proper i (by rw [tag,hh];rfl)
    rw [←E,show (physical δ r N c x).calendarMark N b t i=_ from hh];exact half
  · refine ⟨i,?_⟩
    have E:=proper i (by rw [tag,hp];rfl)
    rw [←E,show (physical δ r N c x).calendarMark N b t i=_ from hp]
    exact gap.trans_le ((min_weight S x).trans (Model.all_weights (tuned S x) p).1)
  · refine ⟨i,?_⟩
    have H:=sat i (by rw [tag,hs];rfl)
    have zn:z i≤0:=H.trans (neg_nonpos.mpr (by positivity))
    have hh:=Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos bp zn))
    rw [Real.sigmoid_zero] at hh
    exact half.trans_le (by simpa only [one_div] using hh)

lemma true_hot (S : Scales δ r N c τ P K) (bp : 0≤B) (acc : ε*c^20≤1)
    (t : Fin (horizon b K P (sweepLength c)))
    (proper : ∀i,tailAt (K:=K) (P:=P) (J:=sweepLength c) N b t i=none →
      (physical δ r N c x).amount ((physical δ r N c x).calendarMark N b t i)=
      Real.sigmoid (-(B*(readout δ r N c x ((physical δ r N c x).coefficients N b t) i+
        thermalError δ r c B (1/c^6) N b x t i))))
    (sat : ∀i,tailAt (K:=K) (P:=P) (J:=sweepLength c) N b t i=some true →
      readout δ r N c x ((physical δ r N c x).coefficients N b t) i+
        thermalError δ r c B (1/c^6) N b x t i≤ -(1/c^6))
    (clock : ∀i,readout δ r N c x (FiveGram.counts B (readout δ r N c x) t) i=
      readout δ r N c x ((physical δ r N c x).coefficients N b t) i+
        thermalError δ r c B (1/c^6) N b x t i) :
    ∃i,5*ε<Real.sigmoid (-(B*readout δ r N c x (FiveGram.counts B (readout δ r N c x) t) i)) := by
  obtain ⟨i,h⟩:=hot_witness S bp acc t _ proper sat
  exact ⟨i,by rw [clock];exact h⟩

end Shooting
end
end LongTails.Proofs.SeparableLogisticNestedPair
