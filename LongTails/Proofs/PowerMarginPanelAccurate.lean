import LongTails.Proofs.PowerMarginPanelInside

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

structure Accurate (P : Memory k d) (x : Point d) (G : Grid k d) (u a : ℝ)
    (v : View k) : Prop where
  live : ∀ i, v.ready i →
    0 < ‖rem P x i‖ ∧ v.left i ≤ ⟪embed i x,G⟫ ∧ ⟪embed i x,G⟫ ≤ v.right i ∧
      v.right i - v.left i ≤ 14*a*‖rem P x i‖
  stale : ∀ i, ¬v.ready i →
    ⟪embed i x,G⟫ ≤ v.left i ∧ v.left i ≤ ⟪embed i x,G⟫ + 4*u

variable {P : Memory k d} {x : Point d} {A G H : Grid k d} {a u c : ℝ} {v : View k}

lemma Width.accurate {w : Width} (h : w.Fits P x A G a) (hh : w.Alike P x G H)
    (hg : w.τ*‖G‖ ≤ w.u) (hc : c ∈ Set.Icc (2:ℝ) 7) :
    Accurate P x G w.u a (w.view P x A H a c) := by
  constructor
  · intro i hi
    change w.active P x i at hi
    have he := abs_le.mp (Width.in_box h hh hi)
    have hm := mul_le_mul_of_nonneg_right hc.1 (w.pos.le.trans (Width.enough h i))
    have hn := mul_le_mul_of_nonneg_right hc.2 (w.pos.le.trans (Width.enough h i))
    refine ⟨w.fresh.trans_le hi,?_⟩
    simp only [Width.view]
    simp only [Width.width,ite_eq_left hi] at he hm hn ⊢
    refine ⟨?_,?_,?_⟩ <;> linarith
  intro i hi
  change ¬w.active P x i at hi
  have hr : ‖rem P x i‖ ≤ w.τ := le_of_not_ge hi
  have ht := (abs_real_inner_le_norm (rem P x i) (G i)).trans
    (mul_le_mul hr (PiLp.norm_apply_le G i) (norm_nonneg _) w.fresh.le)
  have hs := abs_le.mp (ht.trans hg)
  have h₀ := abs_le.mp (hh i)
  simp only [Width.prior,embed_inner,inner_sub_left] at h₀
  simp only [Width.view,Width.center,Width.width,Width.prior,ite_eq_right hi,
    embed_inner,inner_sub_left]
  constructor <;> linarith [w.pos,w.slack,mul_le_mul_of_nonneg_right hc.1 w.pos.le,
    mul_le_mul_of_nonneg_right hc.2 w.pos.le]

namespace Accurate

variable [NeZero k] (h : Accurate P x G u a v)
include h

lemma close (i : Fin k) (hi : i ∈ v.ties) :
    |⟪embed i x,G⟫-v.floorVal| ≤ 14*a*‖rem P x i‖ := by
  obtain ⟨_,h₁,h₂,h₃⟩ := h.live i (((v.mem i).mp hi).1)
  rw [abs_le]
  constructor <;> linarith [v.low i,v.high hi]

lemma others (i : Fin k) (hi : i ∉ v.ties) :
    ⟪embed i x,G⟫ ≤ v.floorVal := by
  by_cases hr : v.ready i
  · exact (h.live i hr).2.2.1.trans (v.rejected hr hi)
  exact (h.stale i hr).1.trans (v.low i)

lemma together : G ∈ cluster P x v.ties (14*a) := by
  intro i hi j hj
  rw [mul_add]
  exact (abs_sub_le _ v.floorVal _).trans (add_le_add (h.close i hi)
    (by rw [abs_sub_comm]; exact h.close j hj))

end Accurate

end LongTails.Proofs.PowerMarginPanel
