import LongTails.Proofs.SeparableLogisticGuardedPairs
import LongTails.Proofs.SeparableLogisticClockAddress

namespace LongTails.Proofs.SeparableLogisticGuardedEpochs

open SeparableLogisticMixedEpoch SeparableLogisticMixedCycle
open SeparableLogisticMixedStages (Timing)
open SeparableLogisticMixedPivots (Gate lower)
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedShape (Scale)
open SeparableLogisticShiftedOutput (Trace)
open SeparableLogisticPivotClock
open SeparableLogisticPivotActions (read)
open SeparableLogisticClockAddress (stream at_block)
open SeparableLogisticGuardedRun (Run)

lemma block {δ r v τ : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (w : Trace K P) (box : w.inside τ) (N : ℤ) (b : ℕ) (k : Fin K) :
    let p := w.state δ r v
    let m := lower δ P
    Run w δ r v m (m/4) (stream N b) (offset b P k) (width P) (p (k+1:ℕ)) (p k) := by
  intro p m
  let f := frame δ r w.β w.κ
  let l := w.inputs k
  let t := offset b P k
  let A := after f (p k) l
  let word := stream (K:=K) (P:=P) N b
  have clk (i : ℕ) (hi : i<width P) : word (t+i)=read N (inner P k i) := at_block N k i hi
  have two (j : Fin P) :
      Run w δ r v m (m/4) word (t+2*(P-1-(j:ℕ))) 2 (A (j+1:ℕ)) (A j) := by
    obtain ⟨v₁,F,G⟩ := SeparableLogisticGuardedPairs.pair S T w box N k j
    let h := 2*(P-1-(j:ℕ))
    have c1 : word (t+h)=read N (.pair k j true) := by
      rw [clk h (by dsimp only [h,width];omega)]
      congr 1
      simpa [location,h] using pair_at k j true
    have c2 : word (t+h+1)=read N (.pair k j false) := by
      rw [Nat.add_assoc,clk (h+1) (by dsimp only [h,width];omega)]
      congr 1
      simpa [location,h] using pair_at k j false
    rw [←c1] at F
    rw [←c2] at G
    exact Run.cons F (Run.cons G (Run.nil _ _))
  have sweep (s : ℕ) (hs : s≤P) :
      Run w δ r v m (m/4) word (t+2*(P-s)) (2*s) (A s) (A 0) := by
    induction s with
    | zero => simpa using (Run.nil (t+2*(P-0)) (A 0))
    | succ j ih =>
      let i : Fin P := ⟨j,by omega⟩
      have L := two i
      have R := ih (by omega)
      have idx : t+2*(P-1-(i:ℕ))+2=t+2*(P-j) := by dsimp only [i];omega
      rw [←idx] at R
      have endPair := L.append R
      simpa only [i,show P-(j+1)=P-1-j by omega,show 2*(j+1)=2+2*j by omega] using endPair
  have ps : Run w δ r v m (m/4) word t (2*P) (A P) (A 0) := by simpa using sweep P le_rfl
  obtain ⟨u₁,u₂,I,H,D⟩ := SeparableLogisticGuardedPairs.reset S T w box N k
  have c1 : word (t+2*P)=read N (.initial k) := by rw [clk (2*P) (by dsimp only [width];omega),initial_at]
  have c2 : word (t+2*P+1)=read N (.third k) := by rw [Nat.add_assoc,clk (2*P+1) (by dsimp only [width];omega),third_at]
  have c3 : word (t+2*P+1+1)=read N (.hot k) := by
    rw [show t+2*P+1+1=t+(2*P+2) by omega,clk (2*P+2) (by dsimp only [width];omega),hot_at]
  rw [←c1] at I
  rw [←c2] at H
  rw [←c3] at D
  exact ps.append (Run.cons I (Run.cons H (Run.cons D (Run.nil _ _))))

lemma all {δ r v τ : ℝ} {K P : ℕ} (S : Scale δ r v) (T : Timing δ τ P K)
    (w : Trace K P) (box : w.inside τ) (N : ℤ) (b : ℕ) :
    let p := w.state δ r v
    let m := lower δ P
    Run w δ r v m (m/4) (stream N b) (b+1) (K*width P) (p K) (p 0) := by
  intro p m
  have go (j : ℕ) (hj : j≤K) :
      Run w δ r v m (m/4) (stream N b) (b+1+(K-j)*width P) (j*width P) (p j) (p 0) := by
    induction j with
    | zero => simpa using (Run.nil (b+1+(K-0)*width P) (p 0))
    | succ j ih =>
      let k : Fin K := ⟨j,by omega⟩
      have A := block S T w box N b k
      have B := ih (by omega)
      have e : K-j=(K-1-j)+1 := by omega
      have idx : offset b P k+width P=b+1+(K-j)*width P := by dsimp only [offset,k];rw [e,Nat.add_mul,Nat.one_mul];omega
      rw [←idx] at B
      have joined := A.append B
      simpa only [offset,k,show K-(j+1)=K-1-j by omega,Nat.succ_mul,Nat.add_comm (width P) (j*width P)] using joined
  simpa using go K le_rfl

end LongTails.Proofs.SeparableLogisticGuardedEpochs
