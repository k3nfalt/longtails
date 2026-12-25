import LongTails.Proofs.FeedbackTrajectory
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open DistributedTemplate
open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

noncomputable section

open OracleTemplate

variable {p : Params}

lemma component {f F : Point p → ℝ} {g G : Point p → Point p} (hL : 0 < p.L)
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (g x) x)
    (hF : ConvexOn ℝ Set.univ F) (hG : ∀ x, HasGradientAt F (G x) x)
    (hl : ∀ x y, ‖(g x + G x) - (g y + G y)‖ ≤ p.L * ‖x-y‖) (x y : Point p) :
    ‖g x - g y‖ ^ 2 ≤ 2 * p.L * gap (f+F) (g+G) x y := by
  have ha : ∀ x, HasGradientAt (f+F) ((g+G) x) x := by
    intro x
    rw [hasGradientAt_iff_hasFDerivAt, Pi.add_apply, map_add]
    exact (hg x).hasFDerivAt.add (hG x).hasFDerivAt
  let w := g x - g y
  let z := x - (1 / p.L) • w
  have hs := Gradient.smooth_upper_bound ha hl x z
  have hb := Gradient.convex_support hF hG x z
  have hd := Gradient.convex_support hc hg y z
  have he := Gradient.convex_support hF hG y x
  have hr : z - y = z - x + (x-y) := by abel
  rw [hr,inner_add_right] at hd
  simp only [Pi.add_apply, inner_add_left] at hs
  have hw : ⟪g x,z-x⟫ - ⟪g y,z-x⟫ + p.L / 2 * ‖z-x‖^2 = -‖g x-g y‖^2/(2*p.L) := by
    rw [← inner_sub_left,show z-x = -((1/p.L) • w) by unfold z; abel,
      inner_neg_right,real_inner_smul_right,norm_neg,norm_smul,Real.norm_of_nonneg (by positivity)]
    unfold w
    rw [real_inner_self_eq_norm_sq]
    field_simp
    ring
  rw [← div_le_iff₀' (by positivity : 0 < 2*p.L)]
  simp only [gap,Pi.add_apply,inner_add_left]
  rw [neg_div] at hw
  linarith only [hs,hb,hd,he,hw]

namespace Trial

variable (a : Trial p)

structure Geometry (f : Point p → ℝ) (u : Point p) : Prop where
  convex : ConvexOn ℝ Set.univ f
  grad : ∀ x, HasGradientAt f (a.G x) x
  lip : ∀ x y, ‖a.G x - a.G y‖ ≤ p.L * ‖x-y‖
  part : ∀ i x y, ‖a.g i x - a.g i y‖ ^ 2 ≤ 2 * p.L * gap f a.G x y
  best : IsMinOn f Set.univ u
  radius : ‖u‖ ≤ p.R

lemma geometry (hL : 0 < p.L) (f : Sites p) (u : Point p)
    (hc : ∀ i, ConvexOn ℝ Set.univ (f i) ∧ ∀ x, HasGradientAt (f i) (a.g i x) x)
    (hl : ∀ x y, ‖gradient (obj f) x - gradient (obj f) y‖ ≤ p.L * ‖x - y‖)
    (hu : IsMinOn (obj f) Set.univ u) (hr : ‖u‖ ≤ p.R) : a.Geometry (obj f) u := by
  have hg : ∀ x, HasGradientAt (obj f) (a.G x) x :=
    by
      intro x
      rw [hasGradientAt_iff_hasFDerivAt, G, map_add]
      exact ((hc 0).2 x).hasFDerivAt.add ((hc 1).2 x).hasFDerivAt
  have he : gradient (obj f) = a.G := funext fun x => (hg x).gradient
  rw [he] at hl
  refine ⟨(hc 0).1.add (hc 1).1, hg,hl,?_,hu,hr⟩
  intro i x y
  fin_cases i
  · exact component hL (hc 0).1 (hc 0).2 (hc 1).1 (hc 1).2 hl x y
  · change ‖a.g 1 x - a.g 1 y‖ ^ 2 ≤ 2*p.L*gap (f 0 + f 1) (a.g 0 + a.g 1) x y
    rw [add_comm (f 0), add_comm (a.g 0)]
    exact component hL (hc 1).1 (hc 1).2 (hc 0).1 (hc 0).2
      (fun z w => by rw [add_comm (a.g 1 z),add_comm (a.g 1 w)]; exact hl z w) x y

variable {f : Point p → ℝ} {u : Point p}

lemma local_smooth (hL : 0 < p.L) (H : a.Geometry f u) (i : Fin 2) (x y : Point p) :
    ‖a.g i x - a.g i y‖ ^ 2 ≤ p.L^2 * ‖x-y‖^2 := by
  have hs := Gradient.smooth_upper_bound H.grad H.lip y x
  have ha := H.part i x y
  unfold gap at ha
  linarith only [ha,mul_le_mul_of_nonneg_left hs hL.le]

lemma initial_grad (H : a.Geometry f u) (hL : 0 < p.L) :
    ‖a.G 0‖ ≤ p.L*p.R := by
  have hu : a.G u = 0 := by
    rw [← (H.grad u).gradient]
    simp [gradient, (H.best.isLocalMin Filter.univ_mem).fderiv_eq_zero]
  have hl := H.lip 0 u
  rw [hu,sub_zero,zero_sub,norm_neg] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left H.radius hL.le)

lemma cost_step (hL : 0 < p.L) (H : a.Geometry f u) (i : Fin 2) (k : ℕ) :
    let s := a.mom k
    let t := a.mom (k+1)
    (k : ℝ)^2 * ‖a.g i (a.y k) - a.g i s.x‖^2 +
        ((k : ℝ)+1)^2 * ‖a.g i t.x - a.g i (a.y k)‖^2 ≤
      8 * charge p.L f a.G s t := by
  let s := a.mom k
  let t := a.mom (k+1)
  let j := (k : ℝ)+1
  have hk : s.k = k := a.index k
  have hp : 0 < mass (k+1) := mass_pos _
  have hx : t.x - a.y k = (j / mass (k+1)) • (t.z - s.z) := by
    have h : t.x = a.y k + (((s.k : ℝ)+1)/mass (s.k+1)) • (t.z - s.z) := rfl
    rw [h,add_sub_cancel_left,hk]
  have hq := a.local_smooth hL H i t.x (a.y k)
  rw [hx,norm_smul,Real.norm_of_nonneg (by unfold j; positivity),norm_sub_rev t.z] at hq
  have hw : j^2 * (j / mass (k+1))^2 ≤ 4 := by
    rw [← mul_pow, ← mul_div_assoc, ← sq j]
    have ht : j^2 / mass (k+1) ≤ 2 := (div_le_iff₀ hp).mpr (weight_sq k)
    nlinarith [show 0 ≤ j^2 / mass (k+1) by positivity]
  have ha := H.part i s.x (a.y k)
  rw [norm_sub_rev] at ha
  have hn : 0 ≤ gap f a.G s.x (a.y k) := sub_nonneg.mpr
    (Gradient.convex_support H.convex H.grad _ _)
  have hm : (k : ℝ)^2 ≤ 4 * mass k := by
    unfold mass
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  dsimp only
  change _ + j^2 * _ ≤ 8 * charge p.L f a.G s t
  unfold charge
  rw [hk]
  change _ ≤ 8 * (p.L * mass k * gap f a.G s.x (a.y k) + p.L^2 * ‖s.z-t.z‖^2 / 2)
  linarith only [mul_le_mul_of_nonneg_left hq (sq_nonneg j),
    mul_le_mul_of_nonneg_right hw (show 0 ≤ p.L^2 * ‖s.z-t.z‖^2 by positivity),
    mul_le_mul_of_nonneg_left ha (sq_nonneg (k : ℝ)),
    mul_le_mul_of_nonneg_right hm (mul_nonneg hL.le hn)]

end Trial

end

end LongTails.Proofs.TimedFeedback
