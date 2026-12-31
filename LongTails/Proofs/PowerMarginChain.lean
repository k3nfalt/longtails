import LongTails.Proofs.PowerMarginRetry
import LongTails.Algorithms.PowerMarginEscalation

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLadder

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
open PowerMarginRepeat
variable (B : ExitLoss f x r h F)
    (Sh : Sample q.κ q.β (2*r/q.a) e q.group)
    (Sl : Sample q.κ q.β (q.a^6*min r q.Δ) e q.group)
    (St : Sample q.κ q.β (2*r/q.a) e q.tests)
open PowerMarginPilot PowerMarginRetry PowerMarginScreen PowerMarginSeparation PowerMarginDensity

noncomputable def floorScale (q : Design) := q.a^15*q.σ*q.Δ

noncomputable def loss (q : Design) (e : ℝ) :=
  (1/2:ℝ)^q.repeats+2*(2*q.rounds*e)+q.cuts*e+(9/10:ℝ)^q.pilots+2*q.pilots*e

structure Start (q : Design) (x z : Ball d) (f : Point d → ℝ) (h : ℝ) : Prop where
  gap : f z.val + q.Δ ≤ f x.val
  atZero : x.val = 0 ∨ f x.val+q.a^13*q.Δ ≤ f 0
  gain : h ≤ q.a^22*q.Δ ∨ x.val = 0 ∧ h ≤ q.a^10*q.Δ

structure Valid (q : Design) (A δ e : ℝ) : Prop where
  pos : 0 < q.Δ
  tol : 0 ≤ e
  pilot : ∀ r, floorScale q ≤ r → Sample q.κ q.β (2*r/q.a) e q.tests
  step : ∀ {d} (f : Point d → ℝ) (x z : Ball d) (h r : ℝ), Start q x z f h →
    floorScale q ≤ r → r ≤ 2 → (x.val = 0 ∨ q.a^15*q.Δ ≤ r) → Decisions q x z f A r δ h e

variable (V : Valid q A δ e) (U : Start q x z f h)

include M R G V U in
lemma alternatives [NeZero d] (hn : Narrow q.L q.K q.σ f x (2*r/q.a)) :
    floorScale q < r ∧ (x.val = 0 ∨ q.a^15*q.Δ ≤ r) := by
  classical
  let g := fun i : Grid d q.L q.K =>
    f (q.σ • vec i) ≤ f x.val+2*r/q.a ∧ f (-(q.σ • vec i)) ≤ f x.val+2*r/q.a
  have hg : 9/10 ≤ ∑ i, if g i then prob i else 0 := hn
  have ha := R.pos
  have hσ := G.pos
  have hΔ := V.pos
  obtain ⟨i,hi⟩ : ∃ i, g i := by
    by_contra! he
    norm_num [he] at hg
  have h₂ (i) := inside_half G.pos G.thin (d := d) (K := q.K) i
  have h₃ : f 0 ≤ f x.val+2*r/q.a := by
    let v := q.σ • vec i
    have h₀ : ‖v‖ ≤ 1/2 := h₂ i
    have hh := M.convex.2 (mem_ball (by linarith : ‖v‖ ≤ 1))
      (mem_ball (by rw [norm_neg]; linarith : ‖-v‖ ≤ 1)) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    rw [show (1/2:ℝ) • v + (1/2:ℝ) • -v = 0 by module,smul_eq_mul,smul_eq_mul] at hh
    unfold v at hh
    linarith only [hh,hi.1,hi.2]
  unfold floorScale
  rcases U.atZero with hx|hx
  · refine ⟨?_,Or.inl hx⟩
    have hs (j) (hj : g j) (s : ℝ) (ht : |s| = 1) :
        (s*q.σ) • vec j ∈ Ball d ∧ f ((s*q.σ) • vec j) ≤ f 0 + 2*r/q.a := by
      rw [mul_smul,← hx]
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht with rfl|rfl
      · rw [one_smul]; exact ⟨mem_ball (by linarith [h₂ j]),hj.1⟩
      · rw [neg_one_smul]; exact ⟨mem_ball (by rw [norm_neg]; linarith [h₂ j]),hj.2⟩
    have hh := lower_scale G.toMesh G.fine_tol hg M.convex M.lip G.pos hs z.property
      hΔ (by rw [← hx]; exact U.gap)
    have ht : q.a^15 ≤ q.a/64 := by
      have he : q.a^14 ≤ q.a := factor ha R.small 13
      linarith only [mul_le_mul_of_nonneg_right (he.trans R.small) ha.le]
    have hh' := mul_le_mul_of_nonneg_right ht (mul_pos hσ hΔ).le
    have hz := mul_le_mul_of_nonneg_right hh ha.le
    rw [mul_assoc (16:ℝ),div_mul_cancel₀ _ ha.ne'] at hz
    linarith only [hz,hh',mul_pos ha (mul_pos hσ hΔ)]
  · have h₄ : q.a^13*q.Δ ≤ 2*r/q.a := by linarith only [h₃,hx]
    rw [le_div_iff₀ ha] at h₄
    have ht := mul_le_mul_of_nonneg_right R.small (show 0 ≤ q.a^14*q.Δ by positivity)
    have h₅ : q.a^15*q.Δ < r := by linarith only [ht,h₄,show 0 < q.a^14*q.Δ by positivity]
    have h₆ : q.σ ≤ 1 := by
      have hh : 1 ≤ √d*q.L := one_le_mul_of_one_le_of_one_le (by
        exact one_le_sqrt.mpr (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)))) (by linarith [G.side])
      exact (le_mul_of_one_le_right hσ.le hh).trans (G.thin.trans (by norm_num))
    have hh := mul_le_mul_of_nonneg_left h₆ (show 0 ≤ q.a^15*q.Δ by positivity)
    exact ⟨by linarith only [hh,h₅],Or.inr h₅.le⟩

end LongTails.Proofs.PowerMarginLadder

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginChain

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

include M R G V in
lemma from_bill [NeZero d] (U : Start q x z f h)
    (B : Ball d → ℝ) (hu : ∀ i, B i ≤ 1) (hb : ∀ v : Ball d, f v.val+h ≤ f x.val → B v ≤ 0)
    (j : ℕ) (r : ℝ) (y : Ball d) (hr : floorScale q ≤ r) (hj : 2 < 2^j*r)
    (hy : r = floorScale q ∨ f x.val+r ≤ path f x y (3/4)) :
    bill p 0 B (climbFrom q x j r y) ≤ j*loss q e := by
  have he := V.tol
  have hl : 0 ≤ loss q e := by unfold loss; positivity
  have hpos : 0 < floorScale q := by
    have ha := R.pos
    have hd := V.pos
    have hs := G.pos
    unfold floorScale
    positivity
  have hp (v : Ball d) : path f x v (3/4) ≤ f x.val + 2 := by
    let w := line x v (3/4)
    have ht := M.lip.dist_le_mul _ w.property _ x.property
    rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul] at ht
    have hh : f w.val-f x.val ≤ 2 := (le_abs_self _).trans
      (ht.trans ((norm_sub_le _ _).trans (by linarith [norm_ball w.property,norm_ball x.property])))
    exact sub_le_iff_le_add'.mp hh
  have hmin : floorScale q ≤ 2 := by
    have hv : q.σ ≤ 1 := by
      have hh : 1 ≤ √d*q.L := one_le_mul_of_one_le_of_one_le
        (one_le_sqrt.mpr (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))) (by linarith [G.side])
      exact (le_mul_of_one_le_right G.pos.le hh).trans (G.thin.trans (by norm_num))
    have hu' : q.a^15 ≤ 1 := (factor R.pos R.small 14).trans (by linarith [R.small])
    have hΔ : q.Δ ≤ 2 := by
      have ht := M.lip.dist_le_mul _ x.property _ z.property
      rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul] at ht
      have hh := (le_abs_self _).trans (ht.trans (norm_sub_le _ _))
      linarith only [hh,U.gap,norm_ball z.property,norm_ball x.property]
    have ha := R.pos
    have hs := G.pos
    have hd := V.pos
    unfold floorScale
    exact (mul_le_of_le_one_left hd.le ((mul_le_of_le_one_left hs.le hu').trans hv)).trans hΔ
  induction j generalizing r y with
  | zero =>
    rw [pow_zero,one_mul] at hj
    rcases hy with h|h <;> linarith [hp y]
  | succ j ih =>
    let C := (j:ℝ)*loss q e
    let W : Exit d → Trial (Pair d) (Ball d) := Sum.elim Trial.done (climbFrom q x j (2*r))
    let F := fun i => bill p 0 B (W i) - C
    have hh : ExitLoss f x r h F := by
      have hc : 0 ≤ C := mul_nonneg (by positivity) hl
      refine ⟨fun i => (sub_le_self _ hc).trans (bounded _ hu),?_,?_⟩
      · intro v hv
        exact (sub_le_self _ hc).trans (hb v hv)
      · intro v hv
        apply sub_nonpos.mpr
        exact ih (2*r) v (by linarith) (by rw [pow_succ] at hj; linarith only [hj]) (Or.inr hv)
    have ht : bill p 0 F (screen q r x (stage q r x y) q.pilots) ≤ loss q e := by
      refine screen_bill M R G hh (V.pilot r hr) he _ _
        (b := (1/2:ℝ)^q.repeats + 2*(2*q.rounds*e)+q.cuts*e) (by positivity) ?_
      intro hn
      obtain ⟨h₀,h₁⟩ := alternatives M R G V U hn
      have hw := hy.resolve_left (ne_of_gt h₀)
      have h₂ : r ≤ 2 := by linarith only [hw,hp y]
      exact stage_bill M R G hn hh (V.step f x z h r U hr h₂ h₁) hw h₂
    unfold F at ht
    simp only [sub_eq_add_neg,offset] at ht
    rw [climbFrom,bind_bill,Nat.cast_succ]
    have hW : W = (fun b : Exit d => match b with
        | .inl v => Trial.done v
        | .inr v => climbFrom q x j (2*r) v) := by funext b; cases b <;> rfl
    rw [hW] at ht
    unfold C at ht
    rw [add_mul,one_mul,add_comm,← sub_le_iff_le_add,sub_eq_add_neg]
    exact ht

end LongTails.Proofs.PowerMarginChain

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginLocalPhase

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

structure Phase (q : Design) (A δ e : ℝ) (j : ℕ) : Prop extends Valid q A δ e where
  start : 2 < 2^j*floorScale q
  first : Sample q.κ q.β (q.a^12*q.Δ) e q.tests
  last : Sample q.κ q.β (q.a^23*q.Δ) e q.tests

noncomputable def phaseError (q : Design) (e : ℝ) (j : ℕ) :=
  j*loss q e + 3*e

lemma loss_nonneg (q : Design) (he : 0 ≤ e) : 0 ≤ loss q e := by unfold loss; positivity

lemma phase_nonneg (q : Design) (he : 0 ≤ e) (j : ℕ) : 0 ≤ phaseError q e j := by
  have := loss_nonneg q he
  unfold phaseError
  positivity

lemma shrink {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/64) {n b : ℕ} (h : b < n) :
    a^n ≤ a^b/64 := by
  have he := pow_le_pow_of_le_one ha.le (show a ≤ 1 by linarith) h
  rw [pow_succ] at he
  linarith only [he,mul_le_mul_of_nonneg_left ha' (show 0 ≤ a^b by positivity)]

variable (Y : Phase q A δ e j)

include M R G Y in
lemma seek_bill [NeZero d] (U : Start q x z f h) (hu : ∀ i, J i ≤ 1)
    (hb : ∀ v : Ball d, f v.val+h ≤ f x.val → J v ≤ 0) :
    bill p 0 J (seek q j x) ≤ j*loss q e :=
  from_bill M R G Y.toValid U J hu hb j _ x le_rfl Y.start (Or.inl rfl)

include M R G Y in
lemma local_bill [NeZero d] (hg : f z.val+2*q.Δ ≤ f x.val)
    (hu : ∀ i, J i ≤ 1) (hb : ∀ v : Ball d, f v.val+q.a^22*q.Δ ≤ f x.val → J v ≤ 0) :
    bill p 0 J (localTrial q j x) ≤ j*loss q e + 2*e := by
  let o := retract (0:Point d)
  have ho : o.val = 0 := retract_eq (mem_ball (by simp))
  have he := Y.tol
  have hn := loss_nonneg q he
  have ht : 0 ≤ j*loss q e := by positivity
  have ha := R.pos
  have hd := Y.pos
  rw [localTrial,bind_bill]
  refine le_trans (test_bill M R Y.first _ _ _ (add_nonneg ht he) (fun _ => bounded _ hu) ?_ ?_) (by ring_nf; exact le_rfl)
  · intro hh
    simp only [ite_true]
    refine (seek_bill M R G Y (z := z) (h := q.a^22*q.Δ) ?_ hu hb).trans (le_add_of_nonneg_right he)
    refine ⟨by linarith,Or.inr ?_,Or.inl le_rfl⟩
    rw [← ho]
    change q.a*(q.a^12*q.Δ) ≤ f o.val-f x.val at hh
    linarith only [hh]
  · intro hh
    simp only [Bool.false_eq_true,ite_false,bind_bill]
    refine test_bill M R Y.first _ _ _ ht (fun _ => bounded _ hu) ?_ ?_
    · intro h₁
      simp only [ite_true,bill]
      apply le_trans _ ht
      apply hb
      linarith only [h₁,mul_le_mul_of_nonneg_right (shrink ha R.small (by decide : 13 < 22)) hd.le,
        show 0 < q.a^13*q.Δ by positivity]
    · intro h₁
      simp only [Bool.false_eq_true,ite_false]
      refine seek_bill M R G Y (z := z) (h := q.a^10*q.Δ)
        ⟨?_,Or.inl ho,Or.inr ⟨ho,le_rfl⟩⟩ hu ?_
      · have hq : q.a^12 ≤ q.a := factor ha R.small 11
        linarith only [hg,h₁,mul_le_mul_of_nonneg_right (hq.trans R.small) hd.le,hd]
      · intro v hv
        apply hb
        linarith only [hv,hh,mul_le_mul_of_nonneg_right (shrink ha R.small (by decide : 10 < 22)) hd.le,
          mul_le_mul_of_nonneg_right (shrink ha R.small (by decide : 10 < 12)) hd.le,
          show 0 < q.a^10*q.Δ by positivity]

include M R G Y in
lemma guard_bill [NeZero d] (z : Ball d) (hu : ∀ i, J i ≤ 1)
    (hb : ∀ v : Ball d, f v.val+q.a^24*q.Δ ≤ f x.val → J v ≤ 0)
    (hc : f x.val ≤ f z.val+2*q.Δ → J x ≤ 0) :
    bill p 0 J (guardStep q j x) ≤ phaseError q e j := by
  let u := fun y => (test q.κ q.β (q.a^23*q.Δ) q.tests x y).map fun b => if b then y else x
  have he := Y.tol
  have ht (v : Ball d) (h : f x.val-f v.val ≤ q.a^23*q.Δ → J x ≤ 0) :
      bill p 0 J (u v) ≤ e := by
    unfold u
    rw [map_bill,← zero_add e]
    refine test_bill M R Y.last _ _ _ le_rfl (fun _ => hu _) ?_ ?_
    · intro hv
      simp only [ite_true]
      apply hb
      linarith only [hv]
    · exact h
  rw [guardStep,bind_bill]
  by_cases hg : f z.val+2*q.Δ ≤ f x.val
  · have hh := local_bill M R G Y (J := fun v => bill p 0 J (u v)+ -e) hg
      (fun i => by linarith only [bounded (p := p) (u i) hu,he])
      (fun v hv => by
        have hh := ht v (fun h => by
          linarith only [h,hv,Y.last.pos,mul_le_mul_of_nonneg_right (shrink R.pos R.small (by decide : 22 < 23)) Y.pos.le])
        linarith only [hh])
    rw [offset] at hh
    change bill p 0 (fun v => bill p 0 J (u v)) _ ≤ _
    unfold phaseError
    linarith only [hh]
  · refine (mono p 0 _ (fun _ => e) _ (fun v => ht v (fun _ => hc (le_of_not_ge hg)))).trans ?_
    rw [constant]
    unfold phaseError
    linarith only [he,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (loss_nonneg q he)]

end LongTails.Proofs.PowerMarginLocalPhase

end
