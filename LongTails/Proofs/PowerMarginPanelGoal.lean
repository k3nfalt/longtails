import LongTails.Proofs.PowerMarginPanelBeam
import LongTails.Proofs.PowerMarginPanelGuess
import LongTails.Proofs.PowerMarginPolicyBound

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

namespace Beam

variable (H : Beam p a)

open PowerMarginExecution PowerMarginPrefix PowerMarginPolicy Gram
open scoped unitInterval

variable [NeZero k] {n : ℕ}

noncomputable def goal (p : Params) (a : ℝ) (G : Grid k p.d) (x : Point p.d) :=
  amp p a * peak x G

lemma expose (G : Grid k d) (v : Point d) : ∃ i, peak v G = ⟪v,G i⟫ := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_sup' univ_nonempty (fun i => ⟪embed i v,G⟫)
  exact ⟨i,h.trans (embed_inner _ _ _)⟩

lemma peak_ge (G : Grid k d) (v : Point d) (i : Fin k) : ⟪v,G i⟫ ≤ peak v G := by
  rw [←embed_inner]
  exact le_sup' (fun j => ⟪embed j v,G⟫) (mem_univ i)

include H

lemma convex (G : Grid k p.d) : ConvexOn ℝ (Ball p.d) (goal p a G) := by
  refine ⟨convex_closedBall _ _,?_⟩
  intro x _ y _ u v hu hv _
  obtain ⟨i,hi⟩ := expose G (u • x + v • y)
  simp only [goal,hi,inner_add_left,real_inner_smul_left,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (peak_ge G x i) (mul_nonneg H.amp_pos.le hu),
    mul_le_mul_of_nonneg_left (peak_ge G y i) (mul_nonneg H.amp_pos.le hv)]

lemma diff_goal (G : Grid k p.d) (hg : deviation G ≤ p.d) (x y : Point p.d) :
    |goal p a G x - goal p a G y| ≤ 2*a*‖x-y‖ := by
  have ha : 0 < a := by linarith [H.lower,H.valid.2.2.2.2.2.2]
  have hd : 0 < (p.d:ℝ) := by exact_mod_cast NeZero.pos p.d
  have h (x y : Point p.d) : peak x G - peak y G ≤ ‖x-y‖*(2*√p.d) := by
    obtain ⟨i,hi⟩ := expose G x
    have hh := (real_inner_le_norm (x-y) (G i)).trans
      (mul_le_mul_of_nonneg_left (row_norm G i hg) (norm_nonneg _))
    rw [inner_sub_left] at hh
    linarith only [hi,peak_ge G y i,hh]
  rw [goal,goal,←mul_sub,abs_mul,abs_of_pos H.amp_pos]
  apply le_trans (mul_le_mul_of_nonneg_left (abs_sub_le_iff.mpr
    ⟨h x y,by rw [norm_sub_rev]; exact h y x⟩) H.amp_pos.le)
  unfold amp
  apply le_of_eq
  field_simp

lemma lip_goal (G : Grid k p.d) (hg : deviation G ≤ p.d) :
    LipschitzOnWith p.G (goal p a G) (Ball p.d) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x _ y _
  rw [Real.dist_eq,dist_eq_norm]
  exact (H.diff_goal G hg x y).trans (mul_le_mul_of_nonneg_right
    (by linarith [H.lipschitz,H.lower,H.valid.2.2.2.2.2.2]) (norm_nonneg _))

lemma span_goal (G : Grid k p.d) (hg : deviation G ≤ p.d) (x y : Ball p.d) :
    |goal p a G x - goal p a G y| ≤ 6*a := by
  have ha : 0 < a := by linarith [H.lower,H.valid.2.2.2.2.2.2]
  refine (H.diff_goal G hg x y).trans ?_
  have ht : ‖x.val-y.val‖ ≤ 2 := by
    linarith [norm_sub_le x.val y.val,mem_closedBall_zero_iff.mp x.property,
      mem_closedBall_zero_iff.mp y.property]
  nlinarith

end Beam

end LongTails.Proofs.PowerMarginPanel
