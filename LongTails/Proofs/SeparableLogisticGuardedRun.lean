import LongTails.Proofs.SeparableLogisticCorrectedTrace

namespace LongTails.Proofs.SeparableLogisticGuardedRun

open SeparableLogisticMixedEpoch SeparableLogisticMixedRows SeparableLogisticMixedWalk
open SeparableLogisticMixedPivots (Gate)
open SeparableLogisticShiftedOutput (Trace)
open SeparableLogisticShiftedScale (frame)
open SeparableLogisticShiftedCalibration (gateLog)
open SeparableLogisticNominalScores (Action amount matrix schedule)
open SeparableLogisticClippedResidual (error)

def guard {K P : ℕ} (w : Trace K P) (d x : ℝ) : Action K P→Prop
  | .half => x=0
  | .saturated true => x≤ -d
  | .saturated false => d≤x
  | .pivot k G => x=gateLog (w.inputs k) G

structure Local {K P : ℕ} (w : Trace K P) (δ r v m d : ℝ) (A : Fin 3→Action K P)
    (p q : State) : Prop where
  advance : let f := frame δ r w.β w.κ
            let h := amount δ r v w
            q=f.advance p (h (A 0)) (h (A 1)) (h (A 2))
  guards : ∀ i,guard w d (scores (frame δ r w.β w.κ) p i) (A i)
  active : ∃ i,m≤amount δ r v w (A i)

inductive Run {K P : ℕ} (w : Trace K P) (δ r v m d : ℝ) (word : ℕ→Fin 3→Action K P) :
    ℕ→ℕ→State→State→Prop
  | nil (t p) : Run w δ r v m d word t 0 p p
  | cons {t j p q u} : Local w δ r v m d (word t) p q →
      Run w δ r v m d word (t+1) j q u → Run w δ r v m d word t (j+1) p u

lemma Run.append {K P : ℕ} {w : Trace K P} {δ r v m d : ℝ} {word : ℕ→Fin 3→Action K P}
    {t a b : ℕ} {p q u : State} (A : Run w δ r v m d word t a p q)
    (B : Run w δ r v m d word (t+a) b q u) : Run w δ r v m d word t (a+b) p u := by
  induction A with
  | nil => simpa using B
  | @cons t j p q u L _ ih =>
    have H := ih (by simpa only [Nat.add_assoc,Nat.add_comm 1 j] using B)
    simpa only [Nat.succ_add] using Run.cons L H

lemma Local.observe {K P : ℕ} {w : Trace K P} {δ r v m d : ℝ} {A : Fin 3→Action K P}
    {p q : State} (L : Local w δ r v m d A p q) (i : Fin 3) :
    let f := frame δ r w.β w.κ
    scores f q i=scores f p i+∑ a,amount δ r v w (A a)*matrix δ r w a i := by
  intro f
  rw [L.advance,scores_add]
  congr 1

lemma certify {K P J : ℕ} {w : Trace K P} {δ r v m d : ℝ} {word : ℕ→Fin 3→Action K P}
    {u : State} (R : Run w δ r v m d word 0 J ⟨0,0,0⟩ u) :
    let z := error (matrix δ r w) (fun (s : Fin J) a => amount δ r v w (word s a))
    ∀ s : Fin J,(∀ a,guard w d (z s a) (word s a)) ∧ ∃ a,m≤amount δ r v w (word s a) := by
  intro z
  let f := frame δ r w.β w.κ
  have use {t n : ℕ} {p q : State} (F : Run w δ r v m d word t n p q) :
      t+n≤J → (∀ i,z t i=scores f p i) → ∀ j,t≤j → j<t+n →
        (∀ i,guard w d (z j i) (word j i)) ∧ ∃ a,m≤amount δ r v w (word j a) := by
    induction F with
    | nil => intro _ _ _ _ _;omega
    | @cons t n p q u L _ ih =>
      intro ub init j lo hi
      by_cases eq : j=t
      · subst j
        exact ⟨fun i => init i ▸ L.guards i,L.active⟩
      · apply ih (by omega) _ j (by omega) (by omega)
        intro i
        have h := SeparableLogisticClippedResidual.error_step (matrix δ r w)
          (fun (s : Fin J) a => amount δ r v w (word s a)) (⟨t,by omega⟩ : Fin J) i
        change z (t+1) i=z t i+_ at h
        rw [h,init,L.observe i]
  intro s
  apply use R (by omega) _ s (by omega) (by have := s.isLt;omega)
  intro i
  fin_cases i <;> simp [z,error,scores,Frame.score₂,Frame.score₃]

lemma exact {J K P : ℕ} {word : ℕ→Fin 3→Action K P} {loc : Fin K×Gate P→Fin J×Fin 3}
    {w : Trace K P} {e : Fin J→Fin 3→ℝ} {δ r v τ B d ξ m : ℝ} {u : State}
    (M : SeparableLogisticCorrectedTrace.Matched (fun s => word s) loc w e δ r v τ B d ξ)
    (R : Run w δ r v m (2*d) word 0 J ⟨0,0,0⟩ u)
    (unit : ∀ a i,|matrix δ r w a i|≤1) (xi : 0≤ξ) (budget : 3*J*ξ≤d)
    (initial : ∀ s : Fin J,∀ a,word s a=.half → (s:ℕ)=0)
    (address : ∀ s : Fin J,∀ a k G,word s a=.pivot k G → loc (k,G)=(s,a))
    (X : ℕ→Fin 3→ℝ) (start : X 0=0)
    (step : ∀ t,X (t+1)=exactStep (frame δ r w.β w.κ) B (X t)) :
    ∀ s : Fin J,∃ a,m-ξ≤sigmoidAt B (X s) a := by
  let G := matrix δ r w
  let q (s : Fin J) (a : Fin 3) := amount δ r v w (word s a)
  let z := error G q
  let E := error G e
  let spec := certify R
  have fit (s : Fin J) (a : Fin 3) : Real.sigmoid (-(B*(z s a+E s a)))=q s a+e s a := by
    have g := (spec s).1 a
    have tail := M.tail s a
    change e s a=(match (word s a).sign with | none => 0 | some b => SeparableLogisticClippedResidual.residual B d b (z s a+E s a)) at tail
    change guard w (2*d) (z s a) (word s a) at g
    have bd := (SeparableLogisticClippedResidual.error_bound xi unit M.small s a).trans budget
    change |E s a|≤d at bd
    dsimp only [q]
    cases h : word s a with
    | half =>
      have eq := initial s a h
      rw [h] at g tail
      change e s a=0 at tail
      change z s a=0 at g
      have ez : E s a=0 := by dsimp only [E,error];simp [eq]
      rw [g,ez,tail];norm_num [amount,Real.sigmoid_def]
    | saturated b =>
      rw [h] at tail g
      change e s a=SeparableLogisticClippedResidual.residual B d b (z s a+E s a) at tail
      rw [tail]
      apply (SeparableLogisticClippedResidual.correct B d b _).symm
      cases b
      · change 2*d≤z s a at g;change d≤z s a+E s a;linarith only [g,(abs_le.mp bd).1]
      · change z s a≤ -(2*d) at g;change z s a+E s a≤ -d;linarith only [g,(abs_le.mp bd).2]
    | pivot k n =>
      rw [h] at tail g
      change e s a=0 at tail
      change z s a=SeparableLogisticShiftedCalibration.gateLog (w.inputs k) n at g
      have pulse := M.gate k n
      rw [address s a k n h] at pulse
      rw [g,tail,add_zero];exact pulse
  have zero : X 0=z 0 := by rw [start];funext a;simp [z,error]
  have eq := SeparableLogisticClippedResidual.exact_path B e z X q zero
    (fun j i => congrFun (step j) i) (fun j i => SeparableLogisticClippedResidual.error_step G q j i) fit
  intro s
  obtain ⟨i,act⟩ := (spec s).2
  refine ⟨i,?_⟩
  change m-ξ≤Real.sigmoid (-(B*X s i))
  rw [eq s s.isLt.le i]
  change m-ξ≤Real.sigmoid (-(B*(z s i+E s i)))
  rw [fit s i]
  have mass : m≤q s i := act
  linarith only [mass,(abs_le.mp (M.small s i)).1]

end LongTails.Proofs.SeparableLogisticGuardedRun
