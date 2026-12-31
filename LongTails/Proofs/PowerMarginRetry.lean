import LongTails.Proofs.PowerMarginMarch
import LongTails.Algorithms.PowerMarginEscalation

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRepeat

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

variable {X Q : Type} [MeasurableSpace Q]

noncomputable def miss : Option X → ℝ
  | none => 1
  | some _ => 0

noncomputable def pay (f : X → ℝ) : Option X → ℝ
  | none => 0
  | some x => f x

lemma retry_bill (p : Kernel Q) (u : Trial Q (Option X)) (x : X) (G : X → ℝ)
    (h : ∀ i, G i ≤ 1) (hm : bill p 0 miss u ≤ 1/2)
    (hp : bill p 0 (pay G) u ≤ e) (he : 0 ≤ e) (n : ℕ) :
    bill p 0 G (retry u x n) ≤ (1/2:ℝ)^n + 2*e := by
  induction n with
  | zero =>
    rw [retry,bill,pow_zero]
    exact (h x).trans (le_add_of_nonneg_right (by positivity))
  | succ n ih =>
    let v := (1/2:ℝ)^n+2*e
    rw [retry,bind_bill]
    refine le_trans (mono p 0 _ (fun i => v*miss i+1*pay G i+0) u ?_) ?_
    · rintro (_|i)
      · simpa [miss,pay,v] using ih
      · simp [miss,pay,bill]
    · have hh := affine p 0 miss (pay G) u v 1 0 0
      simp only [mul_zero,add_zero] at hh ⊢
      rw [hh,pow_succ]
      have hu := mul_le_mul_of_nonneg_left hm (show 0 ≤ v by unfold v; positivity)
      unfold v at *
      linarith only [hu,hp]

lemma retry_depth (u : Trial Q (Option X)) (x : X) (n : ℕ) :
    (retry u x n).depth ≤ n*u.depth := by
  induction n with
  | zero => simp [retry,depth]
  | succ n ih =>
    rw [retry,Nat.succ_mul,add_comm _ u.depth]
    exact bind_depth _ _ fun i => by cases i; exact ih; exact Nat.zero_le _

variable (B : ExitLoss f x r h F)
    (Sh : Sample q.κ q.β (2*r/q.a) e q.group)
    (Sl : Sample q.κ q.β (q.a^6*min r q.Δ) e q.group)
    (St : Sample q.κ q.β (2*r/q.a) e q.tests)

include M R G D P St in
lemma climb_miss (E : Early x z f q.a r q.Δ δ q.τ A) (S : Size q A r) (he : e ≤ 1/4) :
    bill p 0 miss (climb q r x y l) ≤ 1/2 := by
  let W : Grid d q.L q.K → Point d := boostPoints q
  let g := mean (fieldAt p x y l W)
  have hW (i) : W i = (q.a^4/8) • (q.τ • vec i) := rfl
  have hh := PowerMarginBoost.magnitude M R G D P hW E
  have ha := R.pos
  have hr := D.pos
  have ht := G.radius
  have hΔ := E.pos
  have hp : 0 < q.a^5*q.τ*q.Δ*r/256 := by positivity
  have hg : 0 < ‖g‖ := hp.trans_le hh
  have hn := sample_moments (x := x) (y := y) (l := l) (W := W)
    p g G.grid (show √d*q.L ≤ A by linarith [G.width,G.base])
  have hc : 128*r/(q.a*q.Δ) ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [(div_le_iff₀ ha).mp (PowerMarginBoost.small R E),mul_pos ha hΔ]
  have he₀ := (by positivity : 0 ≤ 2*exp (-(q.tests:ℝ)*(q.κ*(2*r/q.a)^q.β/4)^2/8)).trans St.error
  rw [climb,bind_bill,boost,map_bill]
  refine le_trans (cone_bill p (linear p) hn.1 hn.2 hg S.pos (by positivity) hc
    (S.count.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hh 2) (Nat.cast_nonneg _)))
    _ ?_ _ he₀ ?_) (by linarith)
  · intro v
    exact bounded _ (fun i => by cases i <;> simp [miss])
  · intro v hv
    let b := LongTails.Algorithms.PowerMarginBatch.unit v
    have hu := mt (PowerMarginBoost.shallow M R G D P hW E b) (not_le.mpr hv)
    have hx : 2*r/q.a < path f x (line x b (1/3)) (3/4)-f x.val := by
      rw [quarter]; exact not_le.mp hu
    simp only [map_bill]
    rw [← zero_add e]
    refine test_bill M R St _ _ _ le_rfl ?_ ?_ ?_
    · intro i; cases i <;> simp [miss]
    · intro; simp [miss]
    · exact fun h => (not_le.mpr hx h).elim

include M R St B in
lemma climb_pay (he : 0 ≤ e) : bill p 0 (pay F) (climb q r x y l) ≤ e := by
  have ha := R.pos
  rw [climb,bind_bill]
  refine le_trans (mono p 0 _ (fun _ => e) _ ?_) (constant _ _ _).le
  rintro (v|v)
  · exact he
  · simp only [map_bill]
    rw [← zero_add e]
    refine test_bill M R St _ _ _ le_rfl ?_ ?_ ?_
    · intro i; cases i <;> simp [pay,B.le]
    · intro hv
      simp only [ite_true,pay]
      apply B.high
      rw [show q.a*(2*r/q.a)=2*r by field_simp] at hv
      unfold path
      linarith only [hv]
    · intro; simp [pay]

end LongTails.Proofs.PowerMarginRepeat

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginRetry

open PowerMarginWindow PowerMarginTrials PowerMarginBatch PowerMarginSlope PowerMarginMixture
open PowerMarginLocal PowerMarginCalibration DuelingReferenceDrift PowerMarginCone
open PowerMarginDraw PowerMarginRay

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

include M R Sh Sl B in
lemma march_pay (n : ℕ) (v : Ball d) (hh : h ≤ q.a^7*min r q.Δ) (he : 0 ≤ e) :
    bill p 0 (fun b => pay F (verify x b)) (march q r x y l n v) ≤ 2*n*e := by
  let U := fun b => pay F (verify x b)
  have h₀ (b) : U b ≤ 1 := by
    unfold U verify
    split
    · exact zero_le_one
    · exact B.le b
  have h₁ (b) (hb : F b ≤ 0) : U b ≤ 0 := by
    unfold U verify
    split
    · exact le_rfl
    · exact hb
  have ha := R.pos
  change bill p 0 U _ ≤ _
  induction n generalizing v with
  | zero => simp [march,bill,U,pay,verify]
  | succ n ih =>
    have hn : 0 ≤ 2*(n:ℝ)*e := by positivity
    rw [march,bind_bill,Nat.cast_succ]
    refine (test_bill M R Sh _ _ _ (B := 2*n*e+e) (add_nonneg hn he) ?_ ?_ ?_).trans_eq (by ring)
    · intro b; exact bounded _ h₀
    · intro h₁'
      simp only [ite_true,bill]
      apply le_trans _ (add_nonneg hn he)
      apply h₁
      apply B.high
      rw [quarter]
      rw [show q.a*(2*r/q.a)=2*r by field_simp] at h₁'
      linarith only [h₁']
    · intro _
      simp only [Bool.false_eq_true,ite_false,bind_bill]
      refine test_bill M R Sl _ _ _ hn ?_ ?_ ?_
      · intro b; exact bounded _ h₀
      · intro h₁'
        simp only [ite_true,bill]
        apply le_trans _ hn
        apply h₁
        apply B.low
        linarith only [h₁',hh]
      · intro _
        simp only [Bool.false_eq_true,ite_false]
        rw [bind_bill]
        exact (mono p 0 _ (fun _ => 2*n*e) _ ih).trans_eq (constant _ _ _)

include M R G D P Sh Sl in
lemma march_miss (J : Late q A r δ) (hgap : f z.val+q.Δ ≤ f x.val)
    (he : 2*q.rounds*e ≤ 1 ∧ 8 ≤ q.rounds) :
    bill p 0 (fun b => miss (verify x b)) (march q r x y l q.rounds x) ≤ 1/2 := by
  let U := fun b => miss (verify x b)
  have ha := R.pos
  have hr := D.pos
  have hΔ := J.pos
  have hb : ExitLoss f x r (q.a^7*min r q.Δ) U := by
    refine ⟨?_,?_,?_⟩
    · intro b; unfold U verify; split <;> simp [miss]
    · intro v hv
      have hne : v ≠ x := by
        intro h; subst v
        linarith only [hv,show 0 < q.a^7*min r q.Δ by positivity]
      simp [U,verify,hne,miss]
    · intro v _; simp [U,verify,miss]
  exact (march_bill M R G D P J hb Sh Sl hgap x le_rfl he).trans (by norm_num)

structure Decisions (q : Design) (x z : Ball d) (f : Point d → ℝ)
    (A r δ h e : ℝ) : Prop where
  gap : f z.val+q.Δ ≤ f x.val
  low : x.val = 0 ∧ r < q.a^3*q.Δ → Early x z f q.a r q.Δ δ q.τ A ∧ Size q A r
  high : ¬(x.val = 0 ∧ r < q.a^3*q.Δ) →
    Late q A r δ ∧ h ≤ q.a^7*min r q.Δ ∧
      Sample q.κ q.β (2*r/q.a) e q.group ∧ Sample q.κ q.β (q.a^6*min r q.Δ) e q.group
  coarse : Sample q.κ q.β (2*r/q.a) e q.tests
  fine : Sample q.κ q.β (q.a*r) e q.tests
  tol : 0 ≤ e
  small : e ≤ 1/4
  rounds : 2*q.rounds*e ≤ 1 ∧ 8 ≤ q.rounds
  length : 2 ≤ 2^q.cuts*(q.a*r)

variable (J : Decisions q x z f A r δ h e)

include M R G D P B J in
lemma attempt :
    bill p 0 F (retry (once q r x y l) (.inl x) q.repeats) ≤
      (1/2:ℝ)^q.repeats+2*(2*q.rounds*e) := by
  have he := J.tol
  refine retry_bill p _ _ _ B.le ?_ ?_ (by positivity) _
  · rw [once]; split
    next ht =>
      exact climb_miss M R G D P J.coarse (J.low ht).1 (J.low ht).2 J.small
    next ht =>
      obtain ⟨hl,_,h₁,h₂⟩ := J.high ht
      rw [map_bill]
      exact march_miss M R G D P h₁ h₂ hl J.gap J.rounds
  · rw [once]; split
    · refine (climb_pay M R B J.coarse he).trans ?_
      have hh : (8:ℝ) ≤ q.rounds := by exact_mod_cast J.rounds.2
      linarith only [mul_le_mul_of_nonneg_right hh he,he]
    next ht =>
      obtain ⟨_,hh,h₁,h₂⟩ := J.high ht
      rw [map_bill]
      exact march_pay M R B h₁ h₂ _ _ hh he

include M R G P B J in
lemma stage_bill (hy : f x.val+r ≤ path f x y (3/4)) (hr : r ≤ 2) :
    bill p 0 F (stage q r x y) ≤
      (1/2:ℝ)^q.repeats+2*(2*q.rounds*e)+q.cuts*e := by
  have ha := R.pos
  have he := J.tol
  have hr₀ := pos_of_mul_pos_right J.fine.pos ha.le
  rw [stage,bind_bill]
  refine bisect_bill M R J.fine _ _ _ _ _ (by norm_num) (by norm_num) le_rfl
    (by linarith only [J.length]) ?_ ?_ _ (by positivity)
    (fun _ => bounded _ B.le) (fun s hs h => attempt M R G ⟨hr₀,hr,hs,hy,h⟩ P B J)
  · rw [line_eq _ _ (by constructor <;> norm_num),sub_zero,one_smul,zero_smul,add_zero,sub_self]
    positivity
  · have hh : q.a*(q.a*r) ≤ r := by
      rw [← mul_assoc,← sq]
      exact mul_le_of_le_one_left hr₀.le ((factor ha R.small 1).trans (by linarith [R.small]))
    unfold path at hy
    linarith only [hh,hy]

end LongTails.Proofs.PowerMarginRetry

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginPilot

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
open PowerMarginDensity

lemma extended (x : Ball d) {v : Point d} (hv : ‖v‖ ≤ 1/2) :
    (line x (extend x v) (3/4)).val = v := by
  have hh : (4/3:ℝ) • v - (1/3:ℝ) • x.val ∈ Ball d := by
    refine mem_ball ((norm_sub_le _ _).trans ?_)
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4/3),
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/3)]
    linarith only [hv,norm_ball x.property]
  rw [line_eq _ _ (by constructor <;> norm_num),extend,retract_eq hh]
  module

variable {U : Option (Ball d) → ℝ}

include M R St in
lemma certify_bill {v : Point d} (hv : ‖v‖ ≤ 1/2)
    (hU : ∀ i, U i ≤ 1) (hh : ∀ b, f x.val+2*r ≤ path f x b (3/4) → U (some b) ≤ 0)
    {C : ℝ} (hc : 0 ≤ C) (hf : f v ≤ f x.val+2*r/q.a → U none ≤ C) :
    bill p 0 U (certify q r x v) ≤ C+e := by
  have ha := R.pos
  rw [certify,map_bill]
  refine test_bill M R St _ _ _ hc (fun _ => hU _) ?_ ?_
  · intro ht
    simp only [ite_true]
    apply le_trans _ hc
    apply hh
    rw [path,extended x hv]
    rw [show q.a*(2*r/q.a) = 2*r by field_simp,retract_eq (mem_ball (by linarith : ‖v‖ ≤ 1))] at ht
    linarith only [ht]
  · intro ht
    rw [retract_eq (mem_ball (by linarith : ‖v‖ ≤ 1))] at ht
    exact hf (by linarith only [ht])

include M R G St in
lemma pilot_bill (he : 0 ≤ e)
    (hU : ∀ i, U i ≤ 1) (hh : ∀ b, f x.val+2*r ≤ path f x b (3/4) → U (some b) ≤ 0)
    {C : ℝ} (hc : 0 ≤ C) (hf : U none ≤ C) (b : ℝ)
    (hb : 1 ≤ b ∨ 9/10 ≤ b ∧ ¬ Narrow q.L q.K q.σ f x (2*r/q.a)) :
    bill p 0 U (pilot q r x) ≤ b*C + 2*e := by
  classical
  let good := fun i : Grid d q.L q.K => f (q.σ • vec i) ≤ f x.val+2*r/q.a ∧
    f (-(q.σ • vec i)) ≤ f x.val+2*r/q.a
  have ht : ∑ i, (if good i then prob i else 0) ≤ b := by
    rcases hb with h|h
    · refine le_trans (b := ∑ i : Grid d q.L q.K, prob i) (sum_le_sum fun i _ => ?_) (prob_total.le.trans h)
      split
      · exact le_rfl
      · exact (prob_pos _).le
    · exact (le_of_not_ge h.2).trans h.1
  rw [pilot,bind_bill,draw_bill _ _ _ _ (fun i => (prob_pos i).le) prob_total]
  refine le_trans (b := ∑ i, prob i*((if good i then C else 0)+2*e)) ?_ ?_
  · apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (prob_pos _).le
    let v := q.σ • vec i
    have hv : ‖v‖ ≤ 1/2 := inside_half G.pos G.thin i
    have hc' : 0 ≤ if good i then C else 0 := by split <;> first | assumption | exact le_rfl
    rw [bind_bill,show (if good i then C else 0)+2*e = ((if good i then C else 0)+e)+e by ring]
    apply certify_bill M R St hv _ _ (add_nonneg hc' he)
    · intro h
      exact certify_bill M R St (by rw [norm_neg]; exact hv) hU hh hc'
        (fun h' => by rw [ite_eq_left (show good i from ⟨h,h'⟩)]; exact hf)
    · intro j; exact bounded _ hU
    · intro j hj; exact hh _ hj
  · have hj (i) : prob i*(if good i then C else 0) = (if good i then prob i else 0)*C := by split <;> ring
    simp only [mul_add,hj,sum_add_distrib,
      ← sum_mul,prob_total,one_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right ht hc) le_rfl

end LongTails.Proofs.PowerMarginPilot

end

section

open LongTails.Algorithms.PowerMarginSearch LongTails.Algorithms.PowerMarginStep
open LongTails.Algorithms.PowerMarginProbes LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.PowerMarginBatch LongTails.Algorithms.PowerMarginEscalation
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginScreen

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
open PowerMarginPilot PowerMarginRetry

include M R G B St in
lemma screen_bill (he : 0 ≤ e) (u : Trial (Pair d) (Exit d)) (k : ℕ) {b : ℝ} (hb : 0 ≤ b)
    (hf : Narrow q.L q.K q.σ f x (2*r/q.a) → bill p 0 F u ≤ b) :
    bill p 0 F (screen q r x u k) ≤ b+(9/10:ℝ)^k+2*k*e := by
  have ha (j : ℕ) (t : ℝ) (hc : 0 ≤ t) (h : bill p 0 F (screen q r x u j) ≤ t)
      (v : ℝ) (hv : 1 ≤ v ∨ 9/10 ≤ v ∧ ¬Narrow q.L q.K q.σ f x (2*r/q.a)) :
      bill p 0 F (screen q r x u (j+1)) ≤ v*t + 2*e := by
    rw [screen,bind_bill]
    refine pilot_bill M R G St he ?_ ?_ hc h v hv
    · intro i; exact bounded _ B.le
    · intro y; exact B.high y
  by_cases ht : Narrow q.L q.K q.σ f x (2*r/q.a)
  · suffices hc : bill p 0 F (screen q r x u k) ≤ b+2*k*e by linarith [show 0 < (9/10:ℝ)^k by positivity]
    induction k with
    | zero => simpa [screen] using hf ht
    | succ k ih =>
      exact (ha k _ (by positivity) ih 1 (Or.inl le_rfl)).trans_eq (by push_cast; ring)
  · suffices hc : bill p 0 F (screen q r x u k) ≤ (9/10:ℝ)^k+2*k*e by linarith only [hb,hc]
    induction k with
    | zero => simpa [screen] using bounded (p := p) u B.le
    | succ k ih =>
      refine (ha k _ (by positivity) ih _ (Or.inr ⟨le_rfl,ht⟩)).trans ?_
      rw [pow_succ,Nat.cast_succ]
      linarith only [show 0 ≤ (k:ℝ)*e by positivity]

lemma climb_depth : (climb q r x y l).depth ≤ q.size+q.tests := by
  rw [climb]
  refine (bind_depth _ _ ?_).trans (Nat.add_le_add boost_depth le_rfl)
  rintro (v|v)
  · exact Nat.zero_le _
  · simp only [PowerMarginWalk.map_depth]
    exact test_depth _ _

lemma once_depth : (once q r x y l).depth ≤ q.size+q.tests+q.rounds*(3*q.group) := by
  rw [once]
  split
  · exact climb_depth.trans (Nat.le_add_right _ _)
  · rw [PowerMarginWalk.map_depth]
    exact (march_depth _ _).trans (Nat.le_add_left _ _)

noncomputable def cost (q : Design) :=
  q.cuts*q.tests + q.repeats*(q.size+q.tests+q.rounds*(3*q.group))

lemma stage_depth : (stage q r x y).depth ≤ cost q := by
  rw [stage]
  refine (bind_depth _ _ ?_).trans (Nat.add_le_add (bisect_depth _ _ _ _ _) le_rfl)
  intro s
  exact (retry_depth _ _ _).trans (Nat.mul_le_mul_left _ once_depth)

lemma certify_depth (v : Point d) : (certify q r x v).depth ≤ q.tests := by
  rw [certify,PowerMarginWalk.map_depth]
  exact test_depth _ _

lemma pilot_depth : (pilot q r x).depth ≤ 2*q.tests := by
  rw [pilot,two_mul q.tests]
  refine (bind_depth (m := q.tests+q.tests) _ _ ?_).trans ?_
  · intro i
    refine (bind_depth _ _ ?_).trans (Nat.add_le_add_right (certify_depth _) _)
    rintro (_|v)
    · exact certify_depth _
    · exact Nat.zero_le _
  · simp [draw,pick_depth]

lemma screen_depth (u : Trial (Pair d) (Exit d)) (j : ℕ) :
    (screen q r x u j).depth ≤ j*(2*q.tests)+u.depth := by
  induction j with
  | zero => simp [screen]
  | succ j ih =>
    rw [screen,Nat.succ_mul,add_comm _ (2*q.tests),add_assoc]
    refine (bind_depth _ _ ?_).trans (Nat.add_le_add_right pilot_depth _)
    rintro (_|v)
    · exact ih
    · exact Nat.zero_le _

lemma from_depth (x : Ball d) (j : ℕ) (r : ℝ) (y : Ball d) :
    (climbFrom q x j r y).depth ≤ j*(q.pilots*(2*q.tests)+cost q) := by
  induction j generalizing r y with
  | zero => simp [climbFrom,depth]
  | succ j ih =>
    rw [climbFrom,Nat.succ_mul,add_comm (j*_)]
    refine (bind_depth _ _ ?_).trans (Nat.add_le_add_right
      ((screen_depth _ _).trans (Nat.add_le_add le_rfl stage_depth)) _)
    rintro (v|v)
    · exact Nat.zero_le _
    · exact ih _ _

end LongTails.Proofs.PowerMarginScreen

end
