import LongTails.Proofs.PowerMarginTangent
import LongTails.Proofs.PowerMarginCalibration

open LongTails.Proofs.PowerMarginCenter
open LongTails.Setups.StronglyConvexDueling (Ball Point)
open LongTails.Algorithms.PowerMarginCuts LongTails.Algorithms.PowerMarginSearch
open LongTails.Algorithms.PowerMarginStep (Pair)
open LongTails.Algorithms.PowerMarginRay
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open MeasureTheory

namespace LongTails.Proofs.PowerMarginCutTests

open PowerMarginTangent PowerMarginTrials PowerMarginVotes PowerMarginDraw PowerMarginConfidence
open PowerMarginWalk PowerMarginContest PowerMarginCalibration PowerMarginSchedule DuelingReferenceDrift

variable {d : ℕ} {K : Set (Point d)} {a δ ρ : ℝ} {G : NNReal} {q : Plan}
    {f : Point d → ℝ} {p : Kernel (Pair d)} {z v : Point d} {X : Type}

structure Data (p : Kernel (Pair d)) (f : Point d → ℝ) (q : Plan)
    (G : NNReal) (a δ ρ : ℝ) : Prop where
  size : Size q d a
  conv : ConvexOn ℝ (Ball d) f
  lip : LipschitzOnWith G f (Ball d)
  margin : Honest p f q.κ q.β ρ
  pos : 0 < q.κ
  order : 0 < q.β
  tail : Sample q.κ q.β q.e δ q.n
  radius : 16*d*q.r*G ≤ ρ
  nonneg : 0 ≤ δ

lemma one (u : Trial (Pair d) X) (A : X → ℝ) (ha : ∀ x, A x ≤ 1) : bill p 0 A u ≤ 1 :=
  (mono p 0 A (fun _ => 1) u ha).trans_eq (constant p u 1)

lemma higher_bill (D : Data p f q G a δ ρ) (H : Region K) (F : Frame K q.α)
    (hv : ‖v‖ ≤ 1) (hz : ‖z‖ ≤ 1) (A : Bool → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (ha : ∀ b, A b ≤ 1) (hy : f (point F q.r z) ≤ f (point F q.r v) → A true ≤ B)
    (hn : f (point F q.r v) ≤ f (point F q.r z) + q.e → A false ≤ B) :
    bill p 0 A (higher q F v z) ≤ B + δ := by
  let x := retract (point F q.r v)
  let y := retract (point F q.r z)
  have hx : x.val = point F q.r v := retract_eq (feasible H D.size F hv)
  have hy' : y.val = point F q.r z := retract_eq (feasible H D.size F hz)
  have hk := D.pos
  have he := D.size.tol
  have hr := D.size.radius
  have hh : |f x.val - f y.val| ≤ ρ := by
    have h := D.lip.dist_le_mul _ x.property _ y.property
    rw [Real.dist_eq,dist_eq_norm] at h
    refine h.trans ?_
    rw [hx,hy',point,point,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le]
    have hu := (norm_sub_le _ _).trans (add_le_add (apply_bound H F hv) (apply_bound H F hz))
    linarith only [D.radius,mul_le_mul_of_nonneg_left hu (show 0 ≤ (G:ℝ)*q.r by positivity)]
  rw [higher,test,map_bill,← one_mul δ]
  refine control p _ (m := bias p x y) (vote_mgf p measurable_const measurable_const)
    (by positivity : 0 < q.κ*q.e^q.β/4) D.tail.count zero_le_one D.tail.error _ ?_
    (fun _ => (ha _).trans (by linarith))
  intro u hu
  by_cases h : q.κ*q.e^q.β/2 ≤ u
  · simp only [h,decide_true]
    apply hy
    rw [← hx,← hy']
    by_contra! h'
    have ht := D.margin y x ⟨by linarith,by linarith [(abs_le.mp hh).1]⟩
    rw [PowerMarginSchedule.flip] at ht
    have hw : 0 < q.κ*q.e^q.β := by positivity
    linarith only [hw,ht,h,(abs_le.mp hu).2,
      mul_nonneg hk.le (Real.rpow_nonneg (sub_nonneg.mpr h'.le) q.β)]
  · simp only [h,decide_false]
    apply hn
    rw [← hx,← hy']
    by_contra! h'
    have ht := D.margin x y ⟨by linarith,(abs_le.mp hh).2⟩
    have hw : 0 < q.κ*q.e^q.β := by positivity
    linarith only [hw,ht,h,(abs_le.mp hu).1,mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow he.le (show q.e ≤ f x.val - f y.val by linarith) D.order.le) hk.le]

lemma initial_bill (D : Data p f q G a δ ρ) (H : Region K) (F : Frame K q.α)
    (l : List (Point d)) (hl : ∀ v ∈ l, ‖v‖ = 1) (hz : ‖z‖ ≤ 1)
    (A : Point d → ℝ) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ w, A w ≤ 1)
    (hg : ∀ w, ‖w‖ ≤ 1 → f (point F q.r z) ≤ f (point F q.r w) →
      (∀ v ∈ l, f (point F q.r v) ≤ f (point F q.r w) + q.e) → A w ≤ B) :
    bill p 0 A (initial q F l z) ≤ B + l.length*δ := by
  induction l generalizing z with
  | nil =>
    simpa only [initial,bill,List.length_nil,Nat.cast_zero,zero_mul,add_zero] using
      hg z hz le_rfl (by simp)
  | cons v l ih =>
    have hv := (hl v (by simp)).le
    have hl' := fun u hu => hl u (List.mem_cons_of_mem v hu)
    rw [initial,bind_bill,List.length_cons,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    have hd := D.nonneg
    apply higher_bill D H F hv hz _ (by positivity) (fun _ => one _ _ ha)
    · intro h
      simp only [ite_true]
      apply ih hl' hv
      intro w hw h₁ h₂
      apply hg w hw (h.trans h₁)
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h₁.trans (le_add_of_nonneg_right D.size.tol.le)
      exact h₂ u hu
    · intro h
      simp only [Bool.false_eq_true,ite_false]
      apply ih hl' hz
      intro w hw h₁ h₂
      apply hg w hw h₁
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h.trans (add_le_add_left h₁ _)
      exact h₂ u hu


lemma probe_bill (D : Data p f q G a δ ρ) (H : Region K) (F : Frame K q.α)
    (l : List (Point d)) (hl : ∀ v ∈ l, v ∈ axes d) (hz : ‖z‖ ≤ 1) (hne : z ≠ 0)
    (A : Option (Point d) → ℝ) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ w, A w ≤ 1)
    (hy : ∀ v ∈ l, f (point F q.r z) ≤ f (point F q.r (move q.h z v)) →
      A (some (move q.h z v)) ≤ B)
    (hn : (∀ v ∈ l, f (point F q.r (move q.h z v)) ≤ f (point F q.r z) + q.e) →
      A none ≤ B) :
    bill p 0 A (probe q F z l) ≤ B + l.length*δ := by
  induction l with
  | nil => simpa [probe,bill] using hn (by simp)
  | cons v l ih =>
    have hv := hl v (by simp)
    have hd := D.nonneg
    rw [probe,bind_bill,List.length_cons,Nat.cast_succ,add_mul,one_mul,← add_assoc]
    apply higher_bill D H F (move_le D.size hz hne hv) hz _ (by positivity) (fun _ => one _ _ ha)
    · intro h
      simpa [bill] using (hy v (by simp) h).trans
        (le_add_of_nonneg_right (show 0 ≤ (l.length:ℝ)*δ by positivity))
    · intro h
      simp only [Bool.false_eq_true,ite_false]
      refine ih (fun u hu => hl u (List.mem_cons_of_mem _ hu))
        (fun u hu => hy u (List.mem_cons_of_mem _ hu)) ?_
      intro h'
      apply hn
      intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact h
      exact h' u hu

variable [NeZero d]

lemma climb_bill (D : Data p f q G a δ ρ) (H : Region K) (F : Frame K q.α)
    {x : Point d} (hx : x ∈ K) (hg : a ≤ f F.c - f x)
    (A : Point d → ℝ) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ w, A w ≤ 1)
    (hs : ∀ w, w ≠ 0 → (∀ y ∈ K, f y ≤ f F.c → y ∈ slice F w) → A w ≤ B)
    (j : ℕ) (hz : High (q := q) F f z)
    (hsmall : (1-q.h^2/2)^j * ‖z‖^2 * (2*d)^2 < 1) :
    bill p 0 A (LongTails.Algorithms.PowerMarginCuts.climb q F j z) ≤ B + j*(2*d:ℝ)*δ := by
  induction j generalizing z with
  | zero =>
    have h := pow_le_pow_left₀ zero_le_one (length_bound H D.size F D.conv D.lip hx hg hz) 2
    rw [pow_zero] at hsmall
    nlinarith only [h,hsmall]
  | succ j ih =>
    have hd := D.nonneg
    have hne : z ≠ 0 := by
      intro he
      have ht := length_bound H D.size F D.conv D.lip hx hg hz
      norm_num [he] at ht
    rw [LongTails.Algorithms.PowerMarginCuts.climb,bind_bill,Nat.cast_succ,add_mul,one_mul,add_mul,← add_assoc]
    have hu : ((axes d).length : ℝ) = 2*d := by rw [axes_length]; push_cast; rfl
    rw [← hu]
    apply probe_bill D H F (axes d) (fun _ h => h) hz.unit hne _ (by positivity) (fun _ => one _ _ ha)
    · intro v hv h
      rw [hu]
      refine ih ⟨move_le D.size hz.unit hne hv,fun w hw =>
        (hz.axes_le w hw).trans (by gcongr)⟩ ?_
      have hh : 0 ≤ 1-q.h^2/2 := by nlinarith [D.size.step,D.size.small]
      rw [pow_succ,mul_assoc _ (1-q.h^2/2)] at hsmall
      refine lt_of_le_of_lt ?_ hsmall
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (move_sq D.size.step D.size.small hne (axes_norm hv))
          (pow_nonneg hh j)) (sq_nonneg _)
    · intro h
      exact (hs z hne (fun y hy => retain H D.size F D.conv D.lip hx hg hz hne h hy)).trans
        (le_add_of_nonneg_right (by positivity))

lemma normal_bill (D : Data p f q G a δ ρ) (H : Region K) (F : Frame K q.α)
    {x : Point d} (hx : x ∈ K) (hg : a ≤ f F.c - f x)
    (A : Point d → ℝ) {B : ℝ} (hB : 0 ≤ B) (ha : ∀ w, A w ≤ 1)
    (hs : ∀ w, w ≠ 0 → (∀ y ∈ K, f y ≤ f F.c → y ∈ slice F w) → A w ≤ B) :
    bill p 0 A (normal q F) ≤ B + (q.M+1:ℝ)*(2*d)*δ := by
  have hd := D.nonneg
  rw [normal,bind_bill,add_mul,one_mul,add_mul,← add_assoc]
  have hu : ((axes d).length : ℝ) = 2*d := by rw [axes_length]; push_cast; rfl
  rw [← hu]
  apply initial_bill D H F _ (fun _ => axes_norm) (by simp) _ (by positivity) (fun _ => one _ _ ha)
  intro w hw _ hw'
  rw [hu]
  refine climb_bill D H F hx hg A hB ha hs q.M ⟨hw,hw'⟩ ?_
  have hh : 0 ≤ 1-q.h^2/2 := by nlinarith [D.size.step,D.size.small]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (pow_nonneg hh _)
    (by simpa using pow_le_pow_left₀ (norm_nonneg w) hw 2)) (sq_nonneg _)).trans_lt D.size.long

end LongTails.Proofs.PowerMarginCutTests
