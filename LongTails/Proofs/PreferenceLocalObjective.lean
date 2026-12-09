import LongTails.Proofs.PreferenceLinkSecants
import LongTails.Proofs.PreferenceRangeMoments
import LongTails.Algorithms.FlatPreferenceSearch
import LongTails.Proofs.DuelingReferenceDrift

open MeasureTheory Set Metric OracleTemplate
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Setups.FlatPreferenceConvex
open LongTails.Algorithms.FlatPreferenceSearch

namespace LongTails.Proofs.PreferenceLocalObjective

structure Objective (p : Params) (G : NNReal) (f : Point p.d → ℝ) : Prop where
  lipschitz : LipschitzWith G f
  convex : ConvexOn ℝ (Ball p.d) f
  window : 2*(G:ℝ) ≤ p.r

variable {p : Params} {G : NNReal} {f : Point p.d → ℝ}

lemma ball_range (h : Objective p G f) (x y : Ball p.d) : |f x-f y| ≤ 2*(G:ℝ) := by
  have hd := dist_triangle x.val 0 y.val
  have h' := h.lipschitz.dist_le_mul x.val y.val
  rw [Real.dist_eq] at h'
  have hx := DuelingReferenceDrift.norm_ball x.property
  have hy := DuelingReferenceDrift.norm_ball y.property
  rw [dist_zero_right,dist_zero_left] at hd
  exact h'.trans (by nlinarith only [mul_le_mul_of_nonneg_left (by linarith : dist x.val y.val ≤ 2) G.coe_nonneg])

lemma minmax (h : Objective p G f) :
    ∃ x y : Ball p.d, IsMinOn f (Ball p.d) x.val ∧ IsMaxOn f (Ball p.d) y.val := by
  have hc := isCompact_closedBall (0 : Point p.d) 1
  have hn : (Ball p.d).Nonempty := ⟨0,by simp [Ball]⟩
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hn h.lipschitz.continuous.continuousOn
  obtain ⟨y,hy,hmax⟩ := hc.exists_isMaxOn hn h.lipschitz.continuous.continuousOn
  exact ⟨⟨x,hx⟩,⟨y,hy⟩,hmin,hmax⟩

lemma center_value : (center p.d : Point p.d) = 0 :=
  DuelingReferenceDrift.retract_eq (by simp [Ball])

noncomputable def scoreAt (ψ : ℝ → ℝ) (f : Point p.d → ℝ) (R : References p.d) : ℝ → ℝ :=
  PreferenceLinkSecants.population ψ (f 0) (fun i : Fin (R.1+1) => f (R.2 i.val))

noncomputable def width (p : Params) (f : Point p.d → ℝ) (R : References p.d) : ℝ :=
  PreferenceLinkSecants.widthMoment p.k (f 0) (fun i : Fin (R.1+1) => f (R.2 i.val))

noncomputable def slope (p : Params) (B : ℝ) := p.c/(4*2^p.k)*B

def upperSlope (p : Params) := p.C*(p.k+1 : ℝ)*2^p.k

lemma width_nonneg (R : References p.d) : 0 ≤ width p f R := by
  unfold width PreferenceLinkSecants.widthMoment
  positivity

lemma slopes {ψ : ℝ → ℝ} (hf : Objective p G f) (hψ : Transfer p ψ)
    (hc : 0 ≤ p.c) (hC : 0 ≤ p.C) {xstar xmax : Ball p.d}
    (R : References p.d) {x y : ℝ} (hx : f xstar.val ≤ x) (hxy : x ≤ y) (hy : y ≤ f xmax.val) :
    slope p (width p f R)*(y-x) ≤ scoreAt ψ f R y-scoreAt ψ f R x ∧
    ∀ T, |x-f 0| ≤ T → |y-f 0| ≤ T →
      scoreAt ψ f R y-scoreAt ψ f R x ≤ upperSlope p * (width p f R+T^p.k)*(y-x) := by
  have hbound (z : Ball p.d) : -p.r ≤ x-f z ∧ y-f z ≤ p.r := by
    have ha := (abs_le.mp (ball_range hf xstar z)).1
    have hb := (abs_le.mp (ball_range hf xmax z)).2
    constructor <;> linarith only [ha,hb,hx,hy,hf.window]
  have h0 := hbound (center p.d)
  rw [center_value] at h0
  constructor
  · exact PreferenceLinkSecants.population_lower hψ hc (f 0) (fun i : Fin (R.1+1) => f (R.2 i.val)) hxy h0.1 h0.2
      (fun i => (hbound (R.2 i.val)).1) (fun i => (hbound (R.2 i.val)).2)
  · intro T hTx hTy
    rw [add_comm (width p f R)]
    exact PreferenceLinkSecants.population_upper hψ hC (f 0) (fun i : Fin (R.1+1) => f (R.2 i.val)) hxy h0.1 h0.2
      (fun i => (hbound (R.2 i.val)).1) (fun i => (hbound (R.2 i.val)).2) (max_le hTx hTy)

lemma score_extension {ψ : ℝ → ℝ} (hf : Objective p G f) (hψ : Transfer p ψ)
    (hc : 0 ≤ p.c) (hC : 0 ≤ p.C) (R : References p.d) :
    ∃ F : Point p.d → ℝ, (∃ L, LipschitzWith L F) ∧ ∀ x ∈ Ball p.d, F x = scoreAt ψ f R (f x) := by
  obtain ⟨u,v,hu,hv⟩ := minmax hf
  let T : ℝ := 2*(G:ℝ)
  let B := width p f R
  have hB : 0 ≤ B := width_nonneg R
  have hm : 0 ≤ slope p B := by unfold slope; positivity
  have hU : 0 ≤ upperSlope p := by unfold upperSlope; positivity
  have hT : 0 ≤ T := by dsimp [T]; positivity
  let L : NNReal := ⟨upperSlope p * (B+T^p.k), by positivity⟩
  have bound (x y : Ball p.d) (hxy : f x ≤ f y) :
      |scoreAt ψ f R (f y)-scoreAt ψ f R (f x)| ≤ (L:ℝ)*|f y - f x| := by
    have h := slopes hf hψ hc hC (xstar := u) (xmax := v) R (hu x.property) hxy (hv y.property)
    have hx := ball_range hf x (center p.d)
    have hy := ball_range hf y (center p.d)
    rw [center_value] at hx hy
    have hle : 0 ≤ scoreAt ψ f R (f y)-scoreAt ψ f R (f x) :=
      (mul_nonneg hm (sub_nonneg.mpr hxy)).trans h.1
    rw [abs_of_nonneg hle,abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact h.2 T hx hy
  have hl : LipschitzOnWith (L*G) (fun x => scoreAt ψ f R (f x)) (Ball p.d) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hab : |scoreAt ψ f R (f x)-scoreAt ψ f R (f y)| ≤ (L:ℝ)*|f x-f y| := by
      rcases le_total (f y) (f x) with h | h
      · exact bound ⟨y,hy⟩ ⟨x,hx⟩ h
      · simpa only [abs_sub_comm] using bound ⟨x,hx⟩ ⟨y,hy⟩ h
    rw [Real.dist_eq]
    have hlip := hf.lipschitz.dist_le_mul x y
    rw [Real.dist_eq] at hlip
    exact hab.trans ((mul_le_mul_of_nonneg_left hlip L.coe_nonneg).trans_eq (by push_cast; ring))
  obtain ⟨F,hF,heq⟩ := hl.extend_real
  exact ⟨F,⟨L*G,hF⟩,fun x hx => (heq hx).symm⟩

end LongTails.Proofs.PreferenceLocalObjective
