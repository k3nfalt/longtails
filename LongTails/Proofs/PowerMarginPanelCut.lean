import LongTails.Proofs.PowerMarginPanelClip
import LongTails.Proofs.PowerMarginPanelWatch
import LongTails.Proofs.PowerMarginPanelGoal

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

variable (C : Scale)

lemma guess_norm [NeZero d] (x : Ball d) :
    ‖guess k x.val‖ ≤ length k d := by
  have h := length_pos (k:=k) (d:=d)
  rw [guess,norm_smul,norm_neg,Real.norm_of_nonneg h.le]
  exact mul_le_of_le_one_right h.le (mem_closedBall_zero_iff.mp x.property)

omit [NeZero k] in
lemma scaled (G : Grid k d) (x : Point d) :
    C.σ^2*C.cut x G ≤ 4*‖Gram.axis G-x‖^2 := by
  have hp := C.sig.1
  have h : C.σ^2*(normer C.σ / C.σ)^2 ≤ 4 := by
    rw [←mul_pow,mul_div_cancel₀ _ hp.ne',normer,sq_sqrt (by positivity)]
    nlinarith [C.small,C.hs]
  refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)) ?_
  rw [Mask.target,←mul_assoc]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

lemma bad_cut [NeZero d] (G : Grid k d) (hg : (d:ℝ) ≤ deviation G) (x : Ball d) :
    C.σ^2*C.cut (guess k x.val) G ≤ 24*k*deviation G := by
  refine (scaled C G _).trans ?_
  have hh := (norm_sub_le (Gram.axis G) (guess k x.val)).trans
    (add_le_add_right (guess_norm (k:=k) x) _)
  have ht := pow_le_pow_left₀ (norm_nonneg _) hh 2
  linarith only [ht,sq_nonneg (‖Gram.axis G‖ - length k d),axis_sq G,
    length_sq (k:=k) (d:=d),mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α:=ℝ) k)]

include H

lemma good_cut (G : Grid k p.d) (u x : Ball p.d)
    (hu : IsMinOn (goal p a G) (Ball p.d) u.val) :
    C.σ^2*C.cut (guess k x.val) G ≤ 24*k*deviation G +
      8*k*length k p.d/amp p a*loss (goal p a G) u x := by
  refine (scaled C G _).trans ?_
  have hq := length_pos (k:=k) (d:=p.d)
  have ha := H.amp_pos
  have h₁ : goal p a G u.val ≤ goal p a G (unit G) := hu (inside G)
  have h₂ : 8*k*length k p.d*(peak x.val G - peak (unit G) G) ≤
      8*k*length k p.d/amp p a*loss (goal p a G) u x := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left h₁ (goal p a G x.val)) (by positivity : 0 ≤ 8*k*length k p.d/amp p a))
    rw [goal,goal,←mul_sub,←mul_assoc,div_mul_cancel₀ _ ha.ne']
  linarith only [h₂,error_bound G x,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (dpos G)]

lemma exact_reader (G : Grid k p.d) (hg : deviation G ≤ p.d) :
    H.reader G = chance H.transfer (goal p a G) := by
  funext z
  apply Subtype.ext
  change prob p a (peak z.1 G) (peak z.2 G) =
    (1+power p (goal p a G z.1 - goal p a G z.2))/2
  have ht := H.span_goal G hg z.1 z.2
  rw [goal,goal,←mul_sub] at ht
  rw [goal,goal,←mul_sub,prob,cap_eq (by simpa using ht)]

end Beam

end LongTails.Proofs.PowerMarginPanel
