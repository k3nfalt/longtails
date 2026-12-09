import LongTails.Proofs.SeparableLogisticGuardedJunction
import LongTails.Proofs.SeparableLogisticGuardedRun
import LongTails.Proofs.SeparableLogisticClockAddress

namespace LongTails.Proofs.SeparableLogisticGuardedBurn

open SeparableLogisticMixedEpoch (Frame)
open SeparableLogisticMixedBurn SeparableLogisticMixedBurnScores SeparableLogisticShiftedScores
open SeparableLogisticShiftedBurn (index advance)
open SeparableLogisticPivotClock SeparableLogisticPivotActions SeparableLogisticClockAddress
open SeparableLogisticGuardedRun (Local Run guard)
open SeparableLogisticNominalScores (Action amount)
open SeparableLogisticShiftedOutput (Trace)
open SeparableLogisticShiftedScale (frame)

lemma start {K P : ℕ} (N : ℤ) (w : Trace K P) (δ r v d : ℝ) {m : ℝ} (half : m≤1/2) :
    Local w δ r v m d (read N .start) ⟨0,0,0⟩ (pos (frame δ r w.β w.κ) ⟨-1,1,1⟩) := by
  refine ⟨?_,?_,⟨0,half⟩⟩
  · norm_num [pos,SeparableLogisticPivotActions.read,amount]
  · intro i;fin_cases i <;> simp [SeparableLogisticPivotActions.read,SeparableLogisticGuardedRun.guard,SeparableLogisticMixedWalk.scores,Frame.score₂,Frame.score₃]

lemma single {K P : ℕ} (N : ℤ) (w : Trace K P) (δ r v ρ : ℝ) {m : ℝ}
    (C : Cert (frame δ r w.β w.κ) N δ ρ) (hm : m≤1) {x : State} (h : Good N x)
    (live : ¬terminal N x) : let f := frame δ r w.β w.κ
    Local w δ r v m (δ*ρ/12) (read N (.burn x)) (pos f x) (pos f (advance N x)) := by
  intro f
  have s := signs C h live
  refine ⟨?_,?_,?_⟩
  · rcases h.1 with k|k|k
    · simp only [advance,SeparableLogisticPivotActions.read,k,show (-3:ℤ)≠1 by decide,show (-3:ℤ)≠ -1 by decide,
        ite_false,ite_true,false_and,or_self,decide_false]
      ext <;> dsimp [pos,Frame.advance,amount] <;> (try rw [k]) <;> norm_num; ring
    · by_cases g : index N x<0 <;> simp only [advance,SeparableLogisticPivotActions.read,k,show (-1:ℤ)≠1 by decide,show (-1:ℤ)≠ -3 by decide,
        ite_false,ite_true,g,true_and,false_or,decide_true,decide_false] <;> ext <;>
        dsimp [pos,Frame.advance,amount] <;> (try rw [k]) <;> push_cast <;> ring
    · simp only [advance,SeparableLogisticPivotActions.read,k,ite_true,true_or,decide_true]
      ext <;> dsimp [pos,Frame.advance,amount] <;> (try rw [k]) <;> push_cast <;> ring
  · intro i;fin_cases i
    · by_cases k : x.t=1
      · change guard w _ (pos f x).x (.saturated (decide (x.t≠1)))
        simp only [k,ne_eq,not_true_eq_false,decide_false,SeparableLogisticGuardedRun.guard]
        simpa only [ite_eq_left k] using s.1
      · change guard w _ (pos f x).x (.saturated (decide (x.t≠1)))
        simp only [decide_eq_true k,SeparableLogisticGuardedRun.guard];simpa only [ite_eq_right k] using s.1
    · by_cases k : x.t=1 ∨ x.t= -1 ∧ index N x<0
      · change guard w _ (f.score₂ (pos f x)) (.saturated (decide _))
        simp only [decide_eq_true k,SeparableLogisticGuardedRun.guard];simpa only [ite_eq_left k] using s.2.1
      · change guard w _ (f.score₂ (pos f x)) (.saturated (decide _))
        simp only [decide_eq_false k,SeparableLogisticGuardedRun.guard];simpa only [ite_eq_right k] using s.2.1
    · by_cases k : x.t=1
      · change guard w _ (f.score₃ (pos f x)) (.saturated (decide (x.t=1)))
        simp only [decide_eq_true k,SeparableLogisticGuardedRun.guard];simpa only [ite_eq_left k] using s.2.2
      · change guard w _ (f.score₃ (pos f x)) (.saturated (decide (x.t=1)))
        simp only [decide_eq_false k,SeparableLogisticGuardedRun.guard];simpa only [ite_eq_right k] using s.2.2
  · by_cases k : x.t=1
    · exact ⟨2,by simpa [SeparableLogisticPivotActions.read,amount,k] using hm⟩
    · exact ⟨0,by simpa [SeparableLogisticPivotActions.read,amount,k] using hm⟩

lemma first_run {K P b : ℕ} (N : ℤ) (w : Trace K P) (δ r v ρ : ℝ) {m : ℝ}
    (C : Cert (frame δ r w.β w.κ) N δ ρ) (half : m≤1/2)
    (term : terminal N ((advance N)^[b] ⟨-1,1,1⟩))
    (live : ∀ i<b,Good N ((advance N)^[i] ⟨-1,1,1⟩) ∧ ¬terminal N ((advance N)^[i] ⟨-1,1,1⟩)) :
    let f := frame δ r w.β w.κ
    Run w δ r v m (δ*ρ/12) (stream N b) 0 (b+1) ⟨0,0,0⟩ (pos f ⟨-1,7*N,N⟩) := by
  intro f
  let X (j : ℕ) := (advance N)^[j] ⟨-1,1,1⟩
  let wd := stream (K:=K) (P:=P) N b
  have init := start N w δ r v (δ*ρ/12) half
  rw [←at_start (b:=b) N] at init
  have go (j : ℕ) (hj : j≤b) : Run w δ r v m (δ*ρ/12) wd 0 (j+1) ⟨0,0,0⟩ (pos f (X j)) := by
    induction j with
    | zero => exact Run.cons init (Run.nil _ _)
    | succ j ih =>
      have lt : j<b := by omega
      obtain ⟨G,L⟩ := live j lt
      have a := single N w δ r v ρ C (half.trans (by norm_num : (1:ℝ)/2≤1)) G L
      rw [←at_burn (K:=K) (P:=P) N j lt] at a
      have eq : X (j+1)=advance N (X j) := Function.iterate_succ_apply' ..
      rw [←eq] at a
      have head := ih (by omega)
      have one : Run w δ r v m (δ*ρ/12) wd (j+1) 1 (pos f (X j)) (pos f (X (j+1))) :=
        Run.cons a (Run.nil _ _)
      exact head.append (by simpa only [Nat.zero_add] using one)
  obtain ⟨a,b',c⟩ := term
  have eq : X b=⟨-1,7*N,N⟩ := by
    have hu : (X b).u=7*N := b'
    have hv : (X b).v=N := c
    have ht : (X b).t= -1 := a
    cases h : X b with
    | mk t u v => rw [h] at ht hu hv;congr
  simpa only [eq] using go b le_rfl

end LongTails.Proofs.SeparableLogisticGuardedBurn
