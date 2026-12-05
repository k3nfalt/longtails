import LongTails.Proofs.SeparableLogisticNestedPair.MatchedCalendar

namespace LongTails.Proofs.SeparableLogisticNestedPair

open ExpandedClock (visitAt horizon)
open SeparableLogisticMixedBurn (Good terminal)
open Startup (integerState)
open ModularRead (excess)
noncomputable section

lemma start_mark {K P J : ℕ} (w : Model K P J) (N : ℤ) (b : ℕ) (i : Fin 5) :
    w.calendarMark N b 0 i=.half := by
  have h:0<horizon b K P J := by dsimp [horizon,SeparableLogisticPivotClock.length];omega
  rw [Model.calendarMark,dite_eq_left h]
  change mark N _ (ExpandedClock.visit (SeparableLogisticPivotClock.tick N b ⟨0,h⟩)) i=_
  rw [SeparableLogisticPivotActions.zero N h]
  fin_cases i <;> rfl

lemma burn_mark {K P J : ℕ} (w : Model K P J) (N : ℤ) {b j : ℕ} (hj : j<b) :
    w.calendarMark N b (j+1)=
      mark N (excess N j) (.old (.burn (integerState N j)) : ExpandedClock.Visit K P J) := by
  have ub:j+1<horizon b K P J := by dsimp [horizon,SeparableLogisticPivotClock.length];omega
  rw [Model.calendarMark,dite_eq_left ub]
  change mark N _ (ExpandedClock.visit (SeparableLogisticPivotClock.tick N b ⟨j+1,ub⟩))=_
  rw [SeparableLogisticPivotActions.burning N j hj]
  rfl

lemma burn_dose {K P J : ℕ} (w : Model K P J) (N : ℤ) {b j : ℕ} (hj : j<b) (i : Fin 5) :
    w.amount (w.calendarMark N b (j+1) i)=ModularRead.stepWeights N (excess N j) (integerState N j) i := by
  rw [burn_mark w N hj]
  fin_cases i <;> simp [mark,ModularRead.stepWeights,Mark.ofCore,Model.amount,SeparableLogisticPivotActions.read]

lemma burn_counts {K P J : ℕ} (w : Model K P J) (N : ℤ) (b : ℕ)
    (live : ∀j<b,Good N (integerState N j)) :
    ∀j≤b,w.coefficients N b (j+1)=FiveGram.burnWeights (integerState N j) (excess N j) := by
  intro j
  induction j with
  | zero =>
    intro _
    funext i
    simp only [Model.coefficients,start_mark]
    change 0+(1:ℝ)/2=FiveGram.burnWeights ⟨-1,1,1⟩ 0 i
    fin_cases i <;> norm_num [FiveGram.burnWeights]
  | succ j ih =>
    intro bound
    have hj : j<b := by omega
    funext i
    change w.coefficients N b (j+1) i+w.amount (w.calendarMark N b (j+1) i)=_
    rw [ih hj.le,burn_dose w N hj,Startup.integer_succ,show excess N (j+1)=ModularBurn.next N (ModularRead.M N) (excess N j) (integerState N j) from rfl]
    exact (ModularRead.actualCounts (excess N j) (live j hj) i).symm

lemma entrance_of_launch {K P : ℕ} {τ δ r c B Q : ℝ} {N : ℤ} {b : ℕ} (x : Shooting.Controls K P τ c Q)
    (S : Shooting.Scales δ r N c τ Q P K) (M : Shooting.LaunchMatches x δ r B N b)
    (hn : 100≤N) (_odd : Odd N)
    (live : ∀j<b,Good N (integerState N j) ∧ ¬terminal N (integerState N j))
    (end' : terminal N (integerState N b)) :
    let w:=Shooting.physical δ r N c x
    let v:=Shooting.slope N x
    let u:=Shooting.helper N x
    let counts:=w.coefficients N b (b+1)
    let Y:=FiveGram.meanRaw w.Kx v u counts
    let F:=FiveGram.fastRaw w.Kx w.h counts
    let start:=w.after (K*(2*P))
    Y+F=start.p ∧ Y-F=start.m := by
  intro w v u counts Y F start
  have y:=Shooting.launch_range x true
  have z:=Shooting.launch_range x false
  have pair:=ModularRead.rowPair hn y.1 z.1 (integerState N b) (excess N b) (K:=w.Kx)
  have ce:=burn_counts w N b (fun i hi=>(live i hi).1) b le_rfl
  have ee:=ModularRead.end_excess hn live end'
  have eq : counts=FiveGram.burnWeights (integerState N b) (excess N b) := ce
  change FiveGram.meanRaw w.Kx v u counts+FiveGram.fastRaw w.Kx w.h counts=start.p ∧
    FiveGram.meanRaw w.Kx v u counts-FiveGram.fastRaw w.Kx w.h counts=start.m
  rw [eq]
  change _ + _ = ModularRead.read N (excess N b) w.Kx (w.b*Shooting.launch x true) (w.b*Shooting.launch x false) _ ∧
    _ - _ = ModularRead.read N (excess N b) w.Kx (w.b*Shooting.launch x false) (w.b*Shooting.launch x true) _ at pair
  have r1 := pair.1
  have r2 := pair.2
  rw [ee,ModularRead.terminalRead hn _ _ _ _ end'] at r1 r2
  rw [ee]
  have st := Shooting.start_hidden_of_launch S M
  exact ⟨r1.trans st.1.symm,r2.trans st.2.symm⟩

lemma entrance {K P : ℕ} {τ δ r c B Q : ℝ} {N : ℤ} {b : ℕ} (x : Shooting.Controls K P τ c Q)
    (S : Shooting.Scales δ r N c τ Q P K) (M : Shooting.Matches x δ r B N b)
    (hn : 100≤N) (_odd : Odd N)
    (live : ∀j<b,Good N (integerState N j) ∧ ¬terminal N (integerState N j))
    (end' : terminal N (integerState N b)) :
    let w:=Shooting.physical δ r N c x
    let v:=Shooting.slope N x
    let u:=Shooting.helper N x
    let counts:=w.coefficients N b (b+1)
    let Y:=FiveGram.meanRaw w.Kx v u counts
    let F:=FiveGram.fastRaw w.Kx w.h counts
    let start:=w.after (K*(2*P))
    Y+F=start.p ∧ Y-F=start.m := entrance_of_launch x S M.launch hn _odd live end'

end
end LongTails.Proofs.SeparableLogisticNestedPair
