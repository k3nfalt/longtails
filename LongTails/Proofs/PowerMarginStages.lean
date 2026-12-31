import LongTails.Proofs.PowerMarginChain
import LongTails.Proofs.PowerMarginAccuracy

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRegional

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginMixture
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift PowerMarginCone
open PowerMarginWalk PowerMarginDraw PowerMarginRay

variable {d m : ℕ} {A δ T H r l : ℝ} {q : Design}
variable {x y z : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}
variable (M : Model p f ψ q.κ q.β H) (R : Response q.κ q.β H q.a)
variable (G : GridData d q.L q.K m A δ q.σ q.τ T)
variable (D : Ready q.a r l f x y) (P : Narrow q.L q.K q.σ f x (2*r/q.a))
open PowerMarginAdvance PowerMarginBoost PowerMarginMarch PowerMarginAttempt Trial
open LongTails.Algorithms.PowerMarginStage
variable {h e : ℝ} {F : Exit d → ℝ}
open PowerMarginPilot PowerMarginRetry PowerMarginScreen PowerMarginLadder

variable (V : Valid q A δ e)
open PowerMarginChain LongTails.Algorithms.PowerMarginPhases
variable {j : ℕ} {J : Ball d → ℝ}
open LongTails.Algorithms.PowerMarginChampion PowerMarginAmplify PowerMarginLocalPhase
variable {s : ℝ}

noncomputable def moved (s : ℝ) (x : Ball d) (p : Kernel (Pair d)) : Kernel (Pair d) :=
  fun g => p (liftPair s x ∘ g)

def shifted (s : ℝ) (x : Ball d) (f : Point d → ℝ) (v : Point d) :=
  f ((1-s) • x.val+s • v)

lemma relocate_bill (u : Trial (Pair d) (Ball d)) :
    bill p 0 J (relocate _ (lift_measurable s x) u) = bill (moved s x p) 0 J u := by
  induction u <;> simp_all only [relocate,bill,moved]

lemma relocate_depth (u : Trial (Pair d) (Ball d)) :
    (relocate _ (lift_measurable s x) u).depth = u.depth := by
  induction u <;> simp_all only [relocate,depth]

noncomputable def charge (q : Design) (j : ℕ) := j*(q.pilots*(2*q.tests)+cost q)+3*q.tests

lemma step_depth (x : Ball d) : (phaseStep s q j x).depth ≤ charge q j := by
  let b := j*(q.pilots*(2*q.tests)+cost q)
  have hh (y : Ball d) : (seek q j y).depth ≤ b := from_depth y j _ y
  rw [phaseStep,map_depth,relocate_depth,guardStep]
  refine (bind_depth _ _ (m := q.tests) (fun y => by rw [map_depth]; exact test_depth _ _)).trans ?_
  suffices h : (localTrial q j x).depth ≤ q.tests+(q.tests+b) by
    unfold charge
    unfold b at h
    omega
  unfold localTrial
  refine (bind_depth _ _ (m := q.tests+b) ?_).trans (Nat.add_le_add_right (test_depth _ _) _)
  rintro (_|_) <;> simp only [Bool.false_eq_true,ite_true,ite_false]
  · refine (bind_depth _ _ (m := b) ?_).trans (Nat.add_le_add_right (test_depth _ _) _)
    rintro (_|_)
    · exact hh _
    · exact Nat.zero_le _
  · exact (hh _).trans (Nat.le_add_left _ _)

variable (Y : Phase q A δ e j) (hs : s ∈ Set.Ioc (0:ℝ) 1) (hf : ConvexOn ℝ (Ball d) f)
  (U : ∀ v : Ball d, ∃ φ, Model (moved s v p) (shifted s v f) φ q.κ q.β H)

include R G Y U hf hs in
lemma step_bill [NeZero d] (z : Ball d) (hu : ∀ i, J i ≤ 1)
    (hb : ∀ v : Ball d, f v.val+q.a^24*q.Δ ≤ f x.val → J v ≤ 0)
    (hc : s*(f x.val-f z.val) ≤ 2*q.Δ → J x ≤ 0) :
    bill p 0 J (phaseStep s q j x) ≤ phaseError q e j := by
  obtain ⟨φ,hφ⟩ := U x
  have h₀ : s ∈ Set.Icc (0:ℝ) 1 := ⟨hs.1.le,hs.2⟩
  have hx : line x x s = x := by
    apply Subtype.ext
    rw [line_eq x x h₀,← add_smul,sub_add_cancel,one_smul]
  have h (v : Ball d) : shifted s x f v.val = f (line x v s).val := by rw [line_eq x v h₀]; rfl
  rw [phaseStep,map_bill,relocate_bill]
  refine guard_bill hφ R G Y z (fun v => hu _) ?_ ?_
  · intro v hv
    rw [h,h,hx] at hv
    exact hb _ hv
  · intro hv
    rw [h,h,hx] at hv
    rw [hx]
    apply hc
    linarith only [hv,line_upper hf x z h₀]

include R G Y U hf hs in
lemma batch_bill [NeZero d] (z : Ball d) (n : ℕ) (hu : ∀ i, J i ≤ 1)
    (hb : ∀ v : Ball d, s*(f v.val-f z.val) ≤ 2*q.Δ → J v ≤ 0)
    (hx : s*(f x.val-f z.val) ≤ 2*q.Δ+n*(s*(q.a^24*q.Δ))) :
    bill p 0 J (repeatStep (phaseStep s q j) x n) ≤ n*phaseError q e j := by
  suffices aux : ∀ (k : ℕ) (c : ℝ), 2*q.Δ ≤ c → s*(f x.val-f z.val) ≤ c+k*(s*(q.a^24*q.Δ)) →
      ∀ F : Ball d → ℝ, (∀ i, F i ≤ 1) → (∀ v : Ball d, s*(f v.val-f z.val) ≤ c → F v ≤ 0) →
      bill p 0 F (repeatStep (phaseStep s q j) x k) ≤ k*phaseError q e j from
    aux n _ le_rfl hx J hu hb
  intro k
  induction k with
  | zero =>
    simp only [Nat.cast_zero,zero_mul,add_zero,repeatStep,bill]
    exact fun c _ hx' F _ hF => hF x hx'
  | succ k ih =>
    intro c hc hx' F hF hB
    have he := phase_nonneg q Y.tol j
    have h₀ := hs.1
    have ha := R.pos
    have hd := Y.pos
    have hr : 0 < s*(q.a^24*q.Δ) := by positivity
    rw [repeatStep,bind_bill,Nat.cast_succ,add_mul,one_mul]
    have h' := ih (c+s*(q.a^24*q.Δ)) (by linarith only [hr,hc])
      (by rw [Nat.cast_succ] at hx'; linarith only [hx'])
      (fun i => bill p 0 F (phaseStep s q j i) + -phaseError q e j)
      (fun i => by linarith only [bounded (p := p) (phaseStep s q j i) hF,he])
    simp only [offset] at h'
    rw [← sub_le_iff_le_add,sub_eq_add_neg]
    apply h'
    intro v hv
    rw [← sub_eq_add_neg,sub_nonpos]
    refine step_bill R G Y hs hf U z hF ?_ (fun h => hB v (h.trans hc))
    intro w hw
    apply hB
    linarith only [hv,mul_le_mul_of_nonneg_left hw h₀.le]

end LongTails.Proofs.PowerMarginRegional

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginStages

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginMixture
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift PowerMarginCone
open PowerMarginWalk PowerMarginDraw PowerMarginRay

variable {d m : ℕ} {A δ T H r l : ℝ} {q : Design}
variable {x y z : Ball d} {f : Point d → ℝ} {ψ : ℝ → ℝ} {p : Kernel (Pair d)}
variable (M : Model p f ψ q.κ q.β H) (R : Response q.κ q.β H q.a)
variable (G : GridData d q.L q.K m A δ q.σ q.τ T)
variable (D : Ready q.a r l f x y) (P : Narrow q.L q.K q.σ f x (2*r/q.a))
open PowerMarginAdvance PowerMarginBoost PowerMarginMarch PowerMarginAttempt Trial
open LongTails.Algorithms.PowerMarginStage
variable {h e : ℝ} {F : Exit d → ℝ}
open PowerMarginPilot PowerMarginRetry PowerMarginScreen PowerMarginLadder

variable (V : Valid q A δ e)
open PowerMarginChain LongTails.Algorithms.PowerMarginPhases
variable {j : ℕ} {J : Ball d → ℝ}
open LongTails.Algorithms.PowerMarginChampion PowerMarginAmplify PowerMarginLocalPhase
variable {s : ℝ}

open PowerMarginRegional

variable {Q : ℝ → Design} {k n b : ℕ} {E ε B : ℝ}

structure Works (d : ℕ) (p : Kernel (Pair d)) (f : Point d → ℝ)
    (s : ℝ) (q : Design) (j n b : ℕ) (E : ℝ) : Prop where
  depth : charge q j ≤ b
  time : 2 ≤ n*(s*q.a^24)
  ready : ∃ A δ e H T m, Phase q A δ e j ∧ phaseError q e j ≤ E ∧
    Response q.κ q.β H q.a ∧ GridData d q.L q.K m A δ q.σ q.τ T ∧
    ∀ v : Ball d, ∃ φ, Model (moved s v p) (shifted s v f) φ q.κ q.β H

lemma total_depth (x : Ball d) (hb : ∀ t : ℕ, t < k → charge (Q (1/2^(t+1))) j ≤ b) :
    (phases s Q j n x k).depth ≤ k*(n*b) := by
  induction k with
  | zero => simp [phases,depth]
  | succ k ih =>
    rw [phases,Nat.succ_mul]
    apply (bind_depth _ _ (m := n*b) (fun v => repeat_depth v n
      (fun y => (step_depth y).trans (hb k (by omega))))).trans
    exact Nat.add_le_add_right (ih (fun t ht => hb t (by omega))) _

variable [NeZero d] (hs : s ∈ Set.Ioc (0:ℝ) 1) (hf : ConvexOn ℝ (Ball d) f)
    (he : 0 ≤ E) (hx : s*(f x.val-f z.val) ≤ 2)
    (W : ∀ t : ℕ, t < k → (Q (1/2^(t+1))).Δ = 1/2^(t+1) ∧
      Works d p f s (Q (1/2^(t+1))) j n b E)

include hs hf he hx W in
lemma total_bill (hu : ∀ i, J i ≤ 1)
    (hb : ∀ v : Ball d, s*(f v.val-f z.val) ≤ 2/2^k → J v ≤ 0) :
    bill p 0 J (phases s Q j n x k) ≤ k*(n*E) := by
  induction k generalizing J with
  | zero => simpa [phases,bill] using hb x (by simpa using hx)
  | succ k ih =>
    let q := Q (1/2^(k+1))
    obtain ⟨hΔ,V⟩ := W k (by omega)
    obtain ⟨A,δ,e,H,T,m,Y,hE,R,G,U⟩ := V.ready
    have hΔ' : 2/2^(k+1) = 2*q.Δ := by unfold q; rw [hΔ]; ring
    have hΔ'' : 2/2^k = 2*q.Δ+2*q.Δ := by rw [← hΔ',pow_succ]; ring
    let u := fun y : Ball d => repeatStep (phaseStep s q j) y n
    have hu' (i : Ball d) : bill p 0 J (u i) + -(n*E) ≤ 1 := by
      linarith only [bounded (p := p) (u i) hu,mul_nonneg (Nat.cast_nonneg n) he]
    have hb' (i : Ball d) (hi : s*(f i.val-f z.val) ≤ 2/2^k) :
        bill p 0 J (u i) + -(n*E) ≤ 0 := by
      rw [← sub_eq_add_neg,sub_nonpos]
      refine (batch_bill R G Y hs hf U z n hu (fun v hv => hb v (hΔ'.symm ▸ hv)) ?_).trans
        (mul_le_mul_of_nonneg_left hE (by positivity))
      rw [hΔ''] at hi
      exact hi.trans (add_le_add le_rfl (by
        rw [← mul_assoc s,← mul_assoc]
        exact mul_le_mul_of_nonneg_right V.time Y.pos.le))
    have hh := ih (fun t ht => W t (by omega)) hu' hb'
    rw [offset] at hh
    rw [phases,bind_bill,Nat.cast_succ,add_mul,one_mul,← sub_le_iff_le_add,sub_eq_add_neg]
    exact hh

include hs hf he hx W in
lemma final_bill (hB : 0 < B) (hε : 0 < ε) (hF : ∀ v : Ball d, f v.val-f z.val ≤ B)
    (hT : 2/2^k ≤ s*(ε/2)) (hE : B*(k*(n*E)) ≤ ε/2) :
    bill p 0 (fun v : Ball d => f v.val-f z.val) (phases s Q j n x k) ≤ ε := by
  let J : Ball d → ℝ := fun v => B⁻¹ * (f v.val-f z.val+ -(ε/2))
  have hu (i) : J i ≤ 1 := (inv_mul_le_iff₀ hB).mpr (by linarith [hF i])
  have hb (i : Ball d) (hi : s*(f i.val-f z.val) ≤ 2/2^k) : J i ≤ 0 := by
    apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
    linarith only [le_of_mul_le_mul_left (hi.trans hT) hs.1]
  have hh := total_bill hs hf he hx W hu hb
  unfold J at hh
  rw [← mul_zero B⁻¹,PowerMarginTrials.smul,offset,inv_mul_le_iff₀ hB] at hh
  linarith only [hh,hE]

end LongTails.Proofs.PowerMarginStages

end
