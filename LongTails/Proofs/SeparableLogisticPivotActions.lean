import LongTails.Proofs.SeparableLogisticPivotClock
import LongTails.Proofs.SeparableLogisticNominalScores

namespace LongTails.Proofs.SeparableLogisticPivotActions

open SeparableLogisticMixedBurn
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticPivotClock
open SeparableLogisticNominalScores (Action)

def read {K P : ℕ} (N : ℤ) : Tick K P → Fin 3→Action K P
  | .start => fun _ => .half
  | .burn x => ![.saturated (decide (x.t≠1)),.saturated (decide (x.t=1 ∨ x.t= -1 ∧ SeparableLogisticShiftedBurn.index N x<0)),.saturated (decide (x.t=1))]
  | .pair k j true => ![.pivot k (.pair j true),.saturated false,.saturated false]
  | .pair k j false => ![.saturated false,.pivot k (.pair j false),.saturated false]
  | .initial k => ![.pivot k .initial,.saturated false,.saturated false]
  | .third k => ![.saturated false,.saturated true,.pivot k .third]
  | .hot _ => ![.saturated true,.saturated false,.saturated false]

def word {K P : ℕ} (N : ℤ) (b : ℕ) (j : Fin (length b K P)) : Fin 3→Action K P :=
  read N (tick N b j)

lemma zero {K P b : ℕ} (N : ℤ) (lt : 0<length b K P) :
    tick N b (⟨0,lt⟩ : Fin (length b K P))=.start := by simp [tick]

lemma burning {K P b : ℕ} (N : ℤ) (j : ℕ) (hj : j<b) :
    let s : Fin (length b K P) := ⟨j+1,by dsimp only [length];omega⟩
    tick N b s=.burn (((SeparableLogisticShiftedBurn.advance N)^[j]) ⟨-1,1,1⟩) := by
  intro s
  have a : (s:ℕ)≠0 := by dsimp only [s];omega
  have b' : (s:ℕ)≤b := by dsimp only [s];omega
  simp [tick,b',s]

lemma upper {N : ℤ} (y : State) (hy : Good N y) : rank y≤24*N+1 := by
  obtain ⟨ht,_,hv,_,hu,_⟩ := hy;unfold rank;rcases ht with ht|ht|ht <;> omega

lemma choice {N : ℤ} (hn : 2≤N) (x : State) (h : Good N x) :
    ∃ b≤(24*N+2-rank x).toNat, terminal N ((SeparableLogisticShiftedBurn.advance N)^[b] x) ∧
      ∀ i<b,Good N ((SeparableLogisticShiftedBurn.advance N)^[i] x) ∧
        ¬terminal N ((SeparableLogisticShiftedBurn.advance N)^[i] x) := by
  by_cases stop : terminal N x
  · exact ⟨0,Nat.zero_le _,stop,fun i hi => False.elim (by omega)⟩
  obtain ⟨hnext,growth⟩ := SeparableLogisticShiftedBurn.move hn h stop
  obtain ⟨b,ub,t,live⟩ := choice hn _ hnext
  have u := upper _ hnext
  refine ⟨b+1,by omega,by simpa only [Function.iterate_succ_apply] using t,?_⟩
  intro i hi
  cases i with
  | zero => exact ⟨h,stop⟩
  | succ i => simpa only [Function.iterate_succ_apply] using live i (by omega)
termination_by (24*N+2-rank x).toNat
decreasing_by
  have := upper _ hnext
  omega

end LongTails.Proofs.SeparableLogisticPivotActions
