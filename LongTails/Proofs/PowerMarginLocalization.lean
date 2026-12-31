import LongTails.Proofs.PowerMarginCutTests
import LongTails.Proofs.PowerMarginAccuracy

open LongTails.Proofs.PowerMarginCenter
open LongTails.Setups.StronglyConvexDueling (Ball Point)
open LongTails.Algorithms.PowerMarginCuts LongTails.Algorithms.PowerMarginSearch
open LongTails.Algorithms.PowerMarginStep (Pair)
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open MeasureTheory

namespace LongTails.Proofs.PowerMarginLocalization

open PowerMarginTangent PowerMarginCutTests PowerMarginTrials PowerMarginDraw
open PowerMarginWalk PowerMarginCalibration DuelingReferenceDrift

variable {d : ℕ} {K : Set (Point d)} {a δ ρ : ℝ} {G : NNReal} {q : Plan}
    {f : Point d → ℝ} {p : Kernel (Pair d)} {z v : Point d}

lemma initial_depth (F : Frame K q.α) (l : List (Point d)) :
    (initial q F l z).depth ≤ l.length*q.n := by
  induction l generalizing z with
  | nil => simp [initial,Trial.depth]
  | cons v l ih =>
    rw [initial,List.length_cons,Nat.succ_mul,add_comm]
    exact (bind_depth _ _ (fun _ => ih)).trans (Nat.add_le_add_right (test_depth _ _) _)

lemma probe_depth (F : Frame K q.α) (l : List (Point d)) :
    (probe q F z l).depth ≤ l.length*q.n := by
  induction l with
  | nil => simp [probe,Trial.depth]
  | cons v l ih =>
    rw [probe,List.length_cons,Nat.succ_mul,add_comm]
    refine le_trans (bind_depth _ _ ?_) (Nat.add_le_add_right (test_depth _ _) _)
    intro b
    split
    · exact Nat.zero_le _
    exact ih

lemma climb_depth (F : Frame K q.α) (j : ℕ) :
    (climb q F j z).depth ≤ j*(2*d*q.n) := by
  induction j generalizing z with
  | zero => simp [climb,Trial.depth]
  | succ j ih =>
    rw [climb,Nat.succ_mul,add_comm]
    have hh := probe_depth (z := z) F (axes d)
    rw [axes_length] at hh
    refine le_trans (bind_depth _ _ ?_) (Nat.add_le_add_right hh _)
    rintro (_|w)
    · exact Nat.zero_le _
    exact ih

lemma normal_depth (F : Frame K q.α) :
    (normal q F).depth ≤ (q.M+1)*(2*d*q.n) := by
  rw [normal,Nat.succ_mul,add_comm]
  have hh := initial_depth (z := 0) F (axes d)
  rw [axes_length] at hh
  exact (bind_depth _ _ (fun _ => climb_depth F q.M)).trans (Nat.add_le_add_right hh _)

lemma centers_depth (j : ℕ) :
    (centers q j K).depth ≤ j*((q.M+1)*(2*d*q.n)) := by
  induction j generalizing K with
  | zero => simp [centers,Trial.depth]
  | succ j ih =>
    rw [centers,Nat.succ_mul,add_comm (j*_)]
    split
    next h =>
      refine le_trans (bind_depth _ _ ?_) (Nat.add_le_add_right (normal_depth (Classical.choice h)) _)
      intro w
      rw [map_depth]
      exact ih
    exact Nat.zero_le _

lemma miss_cons {X : Type} {j : ℕ} (bad : X → Prop) (x : X) (row : Fin j → X) :
    miss bad (Fin.cons x row) ≤ miss bad row := by
  classical
  by_cases h : ∀ i, bad (row i)
  · simpa [miss,h] using (miss_unit bad (Fin.cons x row)).2
  have hn : ¬∀ i, bad ((Fin.cons x row : Fin (j+1) → X) i) := by
    intro hh
    exact h fun i => by simpa using hh i.succ
  simp [miss,hn,h]

lemma centers_bill [NeZero d] (D : Data p f q G a δ ρ) (H : Region K)
    {x w : Point d} {r : ℝ} (ha₀ : 0 < a) (hx : x ∈ K)
    (hr : 0 < r) (hs : Metric.closedBall w r ⊆ K)
    (hp : 0 < volume.real (Metric.closedBall w r))
    (hgood : ∀ y ∈ Metric.closedBall w r, f y - f x ≤ a)
    (ha' : d*(d*q.α) ≤ 1/32) (hn : 0 ≤ 1-d*q.α)
    (j : ℕ) (hsmall : (1-d*q.α)^j * volume.real K < volume.real (Metric.closedBall w r)) :
    bill p 0 (miss (fun y : Ball d => a < f y.val - f x)) (centers q j K) ≤
      j*((q.M+1:ℝ)*(2*d)*δ) := by
  classical
  let bad := fun y : Ball d => a < f y.val - f x
  have hd := D.nonneg
  induction j generalizing K with
  | zero =>
    rw [pow_zero,one_mul] at hsmall
    exact False.elim ((measureReal_mono hs H.comp.measure_lt_top.ne).not_gt hsmall)
  | succ j ih =>
    have hv := hp.trans_le (measureReal_mono hs H.comp.measure_lt_top.ne)
    have h := frame H.comp H.conv hv hr hs D.size.alpha ha'
    let F := Classical.choice h
    rw [centers,dite_eq_left h,bind_bill,Nat.cast_succ,add_mul,one_mul]
    let A := fun z => bill p 0 (miss bad)
      ((centers q j (slice F z)).map (Fin.cons (retract F.c)))
    have hA (z) : A z ≤ 1 := one _ _ (fun row => (miss_unit bad row).2)
    change bill p 0 A (normal q F) ≤ _
    by_cases hg : a ≤ f F.c - f x
    · refine normal_bill D H F hx hg A (by positivity) hA ?_
      intro z hz ht
      obtain ⟨hc,hv',hvol⟩ := slice_geometry F H.comp H.conv D.size.alpha hz
      have hsmall' : (1-d*q.α)^j * volume.real (slice F z) < volume.real (Metric.closedBall w r) := by
        rw [pow_succ,mul_assoc] at hsmall
        exact (mul_le_mul_of_nonneg_left hvol (pow_nonneg hn _)).trans_lt hsmall
      have hs' : Metric.closedBall w r ⊆ slice F z := fun y hy =>
        ht y (hs hy) (by linarith only [hg,hgood y hy])
      unfold A
      rw [map_bill]
      refine (mono p 0 _ _ _ (miss_cons bad (retract F.c))).trans ?_
      exact ih ⟨hc,hv',Set.Subset.trans Set.inter_subset_left H.sub⟩
        (ht x hx (by linarith only [hg,ha₀])) hs' hsmall'
    · have hn' : ¬bad (retract F.c) := by
        unfold bad
        rw [retract_eq (H.sub F.mem)]
        exact fun hu => hg hu.le
      have hz (z) : A z ≤ 0 := by
        unfold A
        rw [map_bill]
        refine (mono p 0 _ (fun _ => 0) _ ?_).trans_eq (constant p _ 0)
        intro row
        have h' : ¬∀ i, bad ((Fin.cons (retract F.c) row : Fin (j+1) → Ball d) i) :=
          fun hh => hn' (by simpa using hh 0)
        simp [miss,h']
      exact (mono p 0 A (fun _ => 0) _ hz).trans ((constant p _ 0).le.trans (by positivity))

end LongTails.Proofs.PowerMarginLocalization
