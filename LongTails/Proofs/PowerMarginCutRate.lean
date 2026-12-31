import Mathlib.Analysis.Complex.ExponentialBounds
import LongTails.Proofs.PowerMarginLocalization
import LongTails.Proofs.PowerMarginGuarantee
import LongTails.Algorithms.PowerMarginCutPlan

open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Algorithms.PowerMarginCuts LongTails.Algorithms.PowerMarginSearch
open LongTails.Algorithms.PowerMarginChampion
open LongTails.Algorithms.PowerMarginStep (Pair)
open LongTails.Algorithms.DuelingReferenceDescent (retract)
open MeasureTheory Real

namespace LongTails.Proofs.PowerMarginCutRate

open PowerMarginTangent PowerMarginCutTests PowerMarginTrials PowerMarginDraw PowerMarginLocalization
open PowerMarginWalk PowerMarginContest PowerMarginAccuracy PowerMarginAmplify PowerMarginCalibration

variable {d : ℕ} {a δ ρ s κ β : ℝ} {G : NNReal} {q : Plan}
    {f : Point d → ℝ} {p : Kernel (Pair d)}

lemma contraction {L t : ℝ} {j : ℕ} (ht : t ≤ 1) (hj : L < j*t) :
    (1-t)^j < exp (-L) := by
  have hh := pow_le_pow_left₀ (sub_nonneg.mpr ht)
    (show 1-t ≤ exp (-t) by linarith only [add_one_le_exp (-t)]) j
  rw [← exp_nat_mul] at hh
  exact hh.trans_lt (exp_lt_exp.mpr (by linarith))

lemma tune_size (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hs : s ∈ Set.Ioc (0:ℝ) 1) :
    Size (tune d a G s κ β) d a := by
  have hd' : (0:ℝ) < d := by linarith
  have hs' := hs.1
  have hh : 1/(1024*(d:ℝ)^2) ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith [show (1:ℝ) ≤ (d:ℝ)^2 from one_le_pow₀ hd]
  constructor
  · simp only [tune]; positivity
  · simp only [tune]; positivity
  · exact hh
  · simp only [tune]; positivity
  · simp only [tune]
    field_simp
    nlinarith [hs.2]
  · simp only [tune,threshold]; positivity
  · simp only [tune,threshold]
    field_simp
    norm_num
  · let h := 1/(1024*(d:ℝ)^2)
    have hh' : h^2/2 ≤ 1 := by
      have h₁ : 0 < h := by unfold h; positivity
      change h ≤ 1/2 at hh
      nlinarith
    have ht : 2*log (2*d) < trials d * (h^2/2) := by
      have he : 2*log (2*d) < 4*log (4*d) := by
        linarith only [log_le_log (by positivity : (0:ℝ) < 2*d) (show (2:ℝ)*d ≤ 4*d by linarith),
          log_pos (show (1:ℝ) < 4*d by linarith)]
      refine he.trans_le (le_trans ?_ (mul_le_mul_of_nonneg_right
        (Nat.le_ceil (2^23*(d:ℝ)^4*log (4*d))) (by positivity : 0 ≤ h^2/2)))
      unfold h
      field_simp
      norm_num; linarith
    change (1-h^2/2)^(trials d)*(2*d:ℝ)^2 < 1
    refine (mul_lt_mul_of_pos_right (contraction hh' ht) (by positivity : (0:ℝ) < (2*d)^2)).trans_eq ?_
    rw [exp_neg,two_mul,exp_add,exp_log (by positivity),← sq,inv_mul_cancel₀ (by positivity)]

lemma rounds_small (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hG : a < G) :
    (1-d*(1/(32*(d:ℝ)^2)))^(rounds d a G) < (a/(2*G))^d := by
  have hd' : (0:ℝ) < d := by linarith
  have hG' := ha.trans hG
  have he : (d:ℝ)*(1/(32*d^2)) = 1/(32*d) := by field_simp
  rw [he]
  have h₁ : 1/(32*(d:ℝ)) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₂ : d*log (2*G/a) < rounds d a G * (1/(32*(d:ℝ))) := by
    have h := log_pos (show 1 < 2*G/a by rw [lt_div_iff₀ ha]; linarith)
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right
      (Nat.le_ceil (64*d^2*log (2*G/a))) (by positivity : (0:ℝ) ≤ 1/(32*d)))
    field_simp
    linarith
  refine (contraction h₁ h₂).trans_eq ?_
  rw [exp_neg,exp_nat_mul,exp_log (by positivity),← inv_pow,inv_div]

lemma hits [NeZero d] (D : Data p f q G a δ ρ) (ha : 0 < a) (hG : a < G)
    (hα : q.α = 1/(32*d^2)) (w : Ball d)
    (he : rounds d a G*((q.M+1:ℝ)*(2*d)*δ) ≤ 1/2) :
    bill p 0 (miss (fun y : Ball d => a < f y.val - f w.val))
      (centers q (rounds d a G) (Ball d)) ≤ 1/2 := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hd' : (0:ℝ) < d := by linarith
  have hG' := ha.trans hG
  let r := a/(2*G)
  let x := (1-r) • w.val
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by unfold r; rw [div_le_iff₀ (by positivity)]; linarith
  have hw := mem_closedBall_zero_iff.mp w.property
  have hs : Metric.closedBall x r ⊆ Ball d := by
    intro y hy
    have ht : ‖y-x‖ ≤ r := by simpa only [Metric.mem_closedBall,dist_eq_norm] using hy
    have hx : ‖x‖ ≤ 1-r := by
      unfold x
      rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hr')]
      exact mul_le_of_le_one_right (sub_nonneg.mpr hr') hw
    exact mem_closedBall_zero_iff.mpr (by linarith [norm_le_norm_sub_add y x])
  have hgood (y) (hy : y ∈ Metric.closedBall x r) : f y-f w.val ≤ a := by
    have ht : ‖x-w.val‖ ≤ r := by
      rw [show x-w.val = -r • w.val by unfold x; module,norm_smul,norm_neg,Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hw
    have h := D.lip.dist_le_mul _ (hs hy) _ w.property
    rw [Real.dist_eq] at h
    have heq : (G:ℝ)*(r+r) = a := by unfold r; field_simp; ring
    exact (le_abs_self _).trans (h.trans ((mul_le_mul_of_nonneg_left
      ((dist_triangle y x w.val).trans (add_le_add (Metric.mem_closedBall.mp hy)
        (by rwa [dist_eq_norm]))) (by positivity)).trans_eq heq))
  have hv : 0 < volume.real (Ball d) :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume (0 : Point d) one_pos).ne'
      (isCompact_closedBall (0 : Point d) 1).measure_lt_top.ne
  have hh : volume.real (Metric.closedBall x r) = r^d * volume.real (Ball d) := by
    rw [Measure.addHaar_real_closedBall' volume x hr.le,finrank_euclideanSpace_fin]
  have hc : Region (Ball d) := ⟨isCompact_closedBall _ _,convex_closedBall _ _,Set.Subset.rfl⟩
  refine (centers_bill D hc ha w.property hr hs (by rw [hh]; positivity) hgood ?_ ?_ _ ?_).trans he
  · rw [hα]
    field_simp
    nlinarith
  · rw [hα,sub_nonneg]
    field_simp
    nlinarith
  · rw [hα,hh]
    exact mul_lt_mul_of_pos_right (rounds_small hd ha hG) hv


lemma depth (d : ℕ) (a G s : ℝ) (q : Plan) (hm : q.M = trials d) :
    (gather d a G s q).depth ≤ passes a G s * (cap d a G + rounds d a G) * q.n := by
  rw [mul_assoc,add_mul]
  apply repeat_depth
  intro x
  unfold sweep
  have hc := centers_depth (q := q) (K := Ball d) (rounds d a G)
  rw [hm,← mul_assoc (trials d+1),← mul_assoc] at hc
  exact (bind_depth _ _ (fun row => fold_depth _ (contest_depth _ _ _) row x)).trans
    (Nat.add_le_add_right hc _)

lemma accuracy [NeZero d] (D : Data p f q G a δ ρ) (ha : 0 < a) (hG : a < G)
    (hα : q.α = 1/(32*d^2)) (w : Ball d) (hw : IsMinOn f (Ball d) w.val)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (hρ : 2*G*s ≤ ρ) (ht : q.e ≤ s*a)
    (he : rounds d a G*((q.M+1:ℝ)*(2*d)*δ) ≤ 1/2)
    (he' : rounds d a G*(2*G*δ) ≤ s*a) :
    bill p 0 (fun x => f x.val - f w.val) (gather d a G s q) ≤ 16*a := by
  let F := fun x : Ball d => f x.val - f w.val
  let cmp := contest (d := d) s (q.κ*q.e^q.β/4) q.n
  let B := 2*G*δ
  have hd := D.nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : 4*(q.κ*q.e^q.β/4) ≤ q.κ*(s*a)^q.β := by
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow D.size.tol.le ht D.order.le) D.pos.le
  have hk := D.pos
  have he₀ := D.size.tol
  have hc (x y : Ball d) := contest_bill D.conv D.lip D.margin D.order D.pos hs hρ
    (by positivity) ha hm D.tail.count D.tail.error x y (f w.val) (bounded_gap D.lip hw)
  have h₁ (x y) : bill p 0 F (cmp x y) ≤ F x + B :=
    (hc x y).trans (add_le_add (min_le_left _ _) le_rfl)
  let bad := fun y : Ball d => a < f y.val - f w.val
  have h₂ (x y) (hy : ¬bad y) : bill p 0 F (cmp x y) ≤ (1-s)*F x + s*(2*a)+B := by
    have hy' : f y.val-f w.val+a ≤ 2*a := by unfold bad at hy; linarith
    exact (hc x y).trans (add_le_add ((min_le_right _ _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hy' hs.1.le))) le_rfl)
  let u := centers q (rounds d a G) (Ball d)
  have hq : 0 ≤ 1-s/2 := by linarith [hs.2]
  have hstep x : bill p 0 F (sweep cmp u x) ≤ (1-s/2)*F x+(1-(1-s/2))*(6*a) := by
    have h := pass_bound ⟨hs.1.le,hs.2⟩ hB (by positivity : 0 ≤ 2*a)
      (fun y => (bounded_gap D.lip hw _ y.property).1) h₁ h₂ (hits D ha hG hα w he) x
    change bill p 0 F (sweep cmp u x) ≤ (1-s/2)*F x + s*(2*a) + rounds d a G*(2*G*δ) at h
    linarith only [h,he']
  let x := retract (0 : Point d)
  let J := passes a G s
  refine (repeat_bound hq hstep x J).trans ?_
  have hq' : (1-s/2)^J ≤ exp (-(J:ℝ)*s/2) := by
    rw [show -(J:ℝ)*s/2 = J*(-s/2) by ring,exp_nat_mul]
    exact pow_le_pow_left₀ hq (by linarith [add_one_le_exp (-s/2)]) _
  have hl' : F x - 6*a ≤ 2*G := by
    unfold F
    linarith only [(bounded_gap D.lip hw _ x.property).2,ha]
  have ht' : 2*G*exp (-(J:ℝ)*s/2) ≤ a :=
    PowerMarginSelection.repeat_error ha hs.1 (ha.trans hG)
  linarith only [mul_le_mul_of_nonneg_left hl' (pow_nonneg hq J),ha,ht',
    mul_le_mul_of_nonneg_left hq' (by positivity : (0:ℝ) ≤ 2*G)]

lemma cap_bounds (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hG : 16*a ≤ G) :
    1 ≤ (rounds d a G:ℝ) ∧ (rounds d a G:ℝ) ≤ cap d a G ∧
    (cap d a G:ℝ) ≤ 2^33*d^7*log (4*d)*log (2*G/a) := by
  have hg : 0 < (G:ℝ) := by linarith
  have h₁ : 1 ≤ log (2*G/a) := by
    rw [← exp_le_exp,exp_log (by positivity),le_div_iff₀ ha]
    linarith only [mul_lt_mul_of_pos_right (show exp 1 < 3 by linarith [exp_one_lt_d9]) ha,hG,ha]
  have h₂ : 1 ≤ log (4*d) := by
    rw [← exp_le_exp,exp_log (by linarith)]
    linarith [exp_one_lt_d9]
  have h₃ : 1 ≤ 64*(d:ℝ)^2*log (2*G/a) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)) h₁
  have h₄ : 1 ≤ 2^23*(d:ℝ)^4*log (4*d) := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd)) h₂
  refine ⟨h₃.trans (Nat.le_ceil _),?_,?_⟩
  · unfold cap
    push_cast
    exact le_mul_of_one_le_right (by positivity)
      (one_le_mul_of_one_le_of_one_le (by simp) (by linarith))
  have hr : (rounds d a G:ℝ) ≤ 128*d^2*log (2*G/a) := by
    unfold rounds
    exact (Nat.ceil_lt_add_one (by linarith only [h₃])).le.trans (by linarith only [h₃])
  have ht : (trials d:ℝ)+1 ≤ 2^25*d^4*log (4*d) := by
    have h : (trials d:ℝ) < 2^23*(d:ℝ)^4*log (4*d)+1 := Nat.ceil_lt_add_one (by linarith only [h₄])
    linarith only [h,h₄]
  unfold cap
  push_cast
  exact (mul_le_mul hr (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 2*(d:ℝ)))
    (by positivity) (by have := Nat.cast_nonneg (α := ℝ) (rounds d a G); exact this.trans hr)).trans_eq
      (by ring)

lemma sample (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hG : 16*a ≤ G)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (hk : 0 < κ) (β : ℝ) :
    Sample κ β (threshold d s a) (s*a/(4*G*cap d a G)) (tune d a G s κ β).n := by
  have hG' : 0 < (G:ℝ) := by linarith
  have hsp := hs.1
  have hdp : (0:ℝ) < d := by linarith
  obtain ⟨hr,hc,_⟩ := cap_bounds hd ha hG
  have hc' : 0 < (cap d a G:ℝ) := by linarith
  let t := κ*(threshold d s a)^β
  have ht : 0 < t := by unfold t threshold; positivity
  let L := 8*G*cap d a G/(s*a)
  have hL : 1 < L := by
    unfold L
    rw [lt_div_iff₀ (by positivity)]
    linarith only [mul_le_of_le_one_left ha.le hs.2,hG,ha,le_mul_of_one_le_right
      hG'.le (hr.trans hc)]
  have hl := log_pos hL
  change Sample κ β _ _ ⌈128*log L/t^2⌉₊
  refine ⟨by unfold threshold; positivity,Nat.ceil_pos.mpr (by positivity),?_⟩
  have h := (div_le_iff₀ (by positivity : 0 < t^2)).mp (Nat.le_ceil (128*log L/t^2))
  change 2*exp (-((⌈128*log L/t^2⌉₊:ℕ):ℝ)*(t/4)^2/8) ≤ _
  refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (show -((⌈128*log L/t^2⌉₊:ℕ):ℝ)*(t/4)^2/8 ≤ -log L by linarith only [h])) zero_le_two) ?_
  rw [exp_neg,exp_log (by linarith)]
  unfold L
  field_simp
  norm_num

lemma threshold_le (hd : (1:ℝ) ≤ d) (ha : 0 < a) (hs : 0 < s) :
    threshold d s a ≤ s*a := by
  unfold threshold
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hd))

lemma guarantee [NeZero d] (ha : 0 < a) (hG : 16*a ≤ G) (hk : 0 < κ) (hb : 0 < β)
    (hs : s ∈ Set.Ioc (0:ℝ) 1) (hρ : 2*G*s ≤ ρ)
    (hf : ConvexOn ℝ (Ball d) f) (hl : LipschitzOnWith G f (Ball d)) (hp : Honest p f κ β ρ)
    (w : Ball d) (hw : IsMinOn f (Ball d) w.val) :
    bill p 0 (fun x => f x.val - f w.val) (gather d a G s (tune d a G s κ β)) ≤ 16*a := by
  have hd : (1:ℝ) ≤ d := by exact_mod_cast NeZero.pos d
  have hd' : (0:ℝ) < d := by linarith
  have hs' := hs.1
  have hg : 0 < (G:ℝ) := by linarith
  obtain ⟨hr,hc,_⟩ := cap_bounds hd ha hG
  have hc' : (0:ℝ) < cap d a G := by linarith
  let δ := s*a/(4*G*cap d a G)
  let q := tune d a G s κ β
  have hδ : 0 < δ := by unfold δ; positivity
  have hδ' : cap d a G * δ = s*a/(4*G) := by unfold δ; field_simp
  have D : Data p f q G a δ ρ := by
    refine ⟨tune_size hd ha hs,hf,hl,hp,hk,hb,sample hd ha hG hs hk β,?_,hδ.le⟩
    have h : (16:ℝ)*d*(s/(512*d)) ≤ 2*s := by
      field_simp
      nlinarith
    exact (mul_le_mul_of_nonneg_right h hg.le).trans (by linarith only [hρ])
  refine accuracy D ha (by linarith) rfl w hw hs hρ (threshold_le hd ha hs') ?_ ?_
  · rw [← mul_assoc]
    have h : (rounds d a G:ℝ)*((q.M+1:ℝ)*(2*d)) = cap d a G := by
      unfold cap
      push_cast
      rfl
    rw [h,hδ',div_le_iff₀ (by positivity)]
    linarith only [hG,ha,mul_le_of_le_one_left ha.le hs.2]
  · refine le_trans (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*G*δ)) ?_
    rw [mul_left_comm,hδ']
    field_simp
    norm_num

end LongTails.Proofs.PowerMarginCutRate
