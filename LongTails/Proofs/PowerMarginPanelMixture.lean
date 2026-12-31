import LongTails.Proofs.PowerMarginPanelScore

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
variable {α : Type} [Fintype α] (T : α → Tree n p.d) (w : α → ℝ)

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma at_most (hw : ∀ j, 0 ≤ w j) (hw' : ∑ j, w j = 1)
    (G : Grid k p.d)
    (h : ∀ f : Point p.d → ℝ, ConvexOn ℝ (Ball p.d) f →
      LipschitzOnWith p.G f (Ball p.d) → Span p f → ∃ u : Ball p.d,
        IsMinOn f (Ball p.d) u.val ∧
          ∑ j, w j*gain (T j) (chance H.transfer f) (loss f u) ≤ 2*p.ε) :
    ∑ j, w j*H.score C (T j) G ≤
      24*k*deviation G + 8*k*length k p.d/amp p a*(2*p.ε) := by
  have hq := length_pos (k:=k) (d:=p.d)
  have ha := H.amp_pos
  have he := H.valid.2.2.2.2.2.2
  rcases le_total (p.d:ℝ) (deviation G) with hg|hg
  · have ht := sum_le_sum (s:=univ) fun j _ =>
      mul_le_mul_of_nonneg_left (H.bad_score C (T j) G hg) (hw j)
    rw [←sum_mul,hw',one_mul] at ht
    exact ht.trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨u,hu,hv⟩ := h (goal p a G) (H.convex G) (H.lip_goal G hg)
    (fun x y => (H.span_goal G hg x y).trans H.window)
  have ht := sum_le_sum (s:=univ) fun j _ =>
    mul_le_mul_of_nonneg_left (H.good_score C (T j) G hg u hu) (hw j)
  simp only [mul_add,sum_add_distrib,mul_left_comm _ (8*k*length k p.d/amp p a)] at ht
  rw [←sum_mul,hw',one_mul,←mul_sum] at ht
  exact ht.trans (add_le_add_right (mul_le_mul_of_nonneg_left hv (by positivity)) _)

end Beam

end LongTails.Proofs.PowerMarginPanel
