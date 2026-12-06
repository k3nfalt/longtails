import LongTails.Proofs.SeparableLogisticGuardedBurn
import LongTails.Proofs.SeparableLogisticGuardedEpochs

namespace LongTails.Proofs.SeparableLogisticGuardedPath

open SeparableLogisticMixedBurn SeparableLogisticMixedBurnScores
open SeparableLogisticMixedPivots (Gate lower)
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedOutput (Trace)
open SeparableLogisticGuardedRun (Run)
open SeparableLogisticPivotClock SeparableLogisticClockAddress

lemma complete_of_start {δ r τ : ℝ} {b K P : ℕ} {N : ℤ} (hn : 100000≤N)
    (term : terminal N ((SeparableLogisticShiftedBurn.advance N)^[b] ⟨-1,1,1⟩))
    (live : ∀ i<b,Good N ((SeparableLogisticShiftedBurn.advance N)^[i] ⟨-1,1,1⟩) ∧
      ¬terminal N ((SeparableLogisticShiftedBurn.advance N)^[i] ⟨-1,1,1⟩))
    (S : Scale δ r ((N:ℝ)/2)) (T : Timing δ τ P K) (kp : 0<K) (w : Trace K P)
    (box : w.inside τ)
    (start : w.state δ r ((N:ℝ)/2) K = (frame δ r w.β w.κ).advance ⟨0,0,0⟩
      (8*((N:ℝ)/2)-1/2) (7*((N:ℝ)/2)) ((N:ℝ)/2)) :
    let m := lower δ P
    let _f := frame δ r w.β w.κ
    Run w δ r ((N:ℝ)/2) m (2*(m/8)) (stream N b) 0 (length b K P) ⟨0,0,0⟩ (w.state δ r ((N:ℝ)/2) 0) := by
  intro m f
  let ρ := ((1-δ)^2)^P
  have cut := mul_le_mul_of_nonneg_right T.tail S.pos.le
  have half : m≤1/2 := by dsimp only [m,lower];linarith only [cut,S.tiny]
  have C := SeparableLogisticGuardedJunction.cert_of_start hn kp S T box start
  have A := SeparableLogisticGuardedBurn.first_run N w δ r ((N:ℝ)/2) ρ C half term live
  have B := SeparableLogisticGuardedEpochs.all S T w box N b
  have eq : pos f ⟨-1,7*N,N⟩=w.state δ r ((N:ℝ)/2) K := by
    rw [start];dsimp only [pos];congr 1 <;> push_cast <;> ring
  change Run w δ r ((N:ℝ)/2) m (δ*ρ/12) (stream N b) 0 (b+1) _ (pos f ⟨-1,7*N,N⟩) at A
  rw [eq,show δ*ρ/12=m/4 by dsimp only [m,lower,ρ];ring] at A
  rw [show 2*(m/8)=m/4 by ring]
  exact A.append (by simpa only [Nat.zero_add] using B)

lemma complete {δ r τ B ξ : ℝ} {b K P : ℕ} {N : ℤ} (hn : 100000≤N)
    (term : terminal N ((SeparableLogisticShiftedBurn.advance N)^[b] ⟨-1,1,1⟩))
    (live : ∀ i<b,Good N ((SeparableLogisticShiftedBurn.advance N)^[i] ⟨-1,1,1⟩) ∧
      ¬terminal N ((SeparableLogisticShiftedBurn.advance N)^[i] ⟨-1,1,1⟩))
    (S : Scale δ r ((N:ℝ)/2)) (T : Timing δ τ P K) (kp : 0<K) (w : Trace K P)
    (e : Fin (length b K P)→Fin 3→ℝ)
    (M : SeparableLogisticCorrectedTrace.Matched (fun s => stream N b (s:ℕ)) (slot b) w e δ r
      ((N:ℝ)/2) τ B (lower δ P/8) ξ) :
    let m := lower δ P
    let _f := frame δ r w.β w.κ
    Run w δ r ((N:ℝ)/2) m (2*(m/8)) (stream N b) 0 (length b K P) ⟨0,0,0⟩ (w.state δ r ((N:ℝ)/2) 0) :=
  complete_of_start hn term live S T kp w M.box M.start

end LongTails.Proofs.SeparableLogisticGuardedPath
