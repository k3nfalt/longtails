import LongTails.Proofs.PowerMarginPanelSight

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Width

variable (w : Width) (P : Memory k d) (x : Point d)
    (B G H : Grid k d) (a : ℝ)

def Fits :=
  w.q ≤ a*w.τ ∧
  ∀ i, w.active P x i →
    |⟪embed i x,G⟫ - w.center P x B G i| ≤ a*‖rem P x i‖

def Alike := ∀ i, |prior P x G i - prior P x H i| ≤ w.q

variable {w P x B G H a} {i : Fin k}

lemma enough (h : w.Fits P x B G a) (i : Fin k) :
    w.q ≤ w.width P x i a := by
  have ha : 0 ≤ a := nonneg_of_mul_nonneg_left (w.pos.le.trans h.1) w.fresh
  rw [width]
  split
  · next hi => exact h.1.trans (mul_le_mul_of_nonneg_left hi ha)
  exact le_rfl

lemma alike_center (h : w.Alike P x G H) (B : Grid k d) (i : Fin k) :
    |w.center P x B G i - w.center P x B H i| ≤ w.q := by
  rw [center,center,add_sub_add_right_eq_sub]
  exact h i

lemma in_box (h : w.Fits P x B G a) (hh : w.Alike P x G H) (hi : w.active P x i) :
    |⟪embed i x,G⟫-w.center P x B H i| ≤ 2*w.width P x i a := by
  have he := enough h i
  have ht := (abs_sub_le _ _ _).trans (add_le_add (h.2 i hi) (alike_center hh B i))
  rw [width,ite_eq_left hi] at he ⊢
  linarith

lemma nested {A : Grid k d} {b : ℝ} (ha : a ≤ b)
    (h : w.Fits P x B G b) (hf : w.Fits P x A G a) (hh : w.Alike P x G H) :
    (w.view P x B G b 5).Covers (w.view P x A H a 2) ∧
    (w.view P x B H b 7).Covers (w.view P x B G b 5) := by
  have h₁ (j : Fin k) : w.width P x j a ≤ w.width P x j b := by
    unfold width
    split
    · exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
    exact le_rfl
  have h₂ (j : Fin k) :
      |w.center P x B G j - w.center P x A H j| ≤ 3*w.width P x j b := by
    by_cases hj : w.active P x j
    · have ht := h.2 j hj
      have he := in_box hf hh hj
      have hu := h₁ j
      simp only [width,ite_eq_left hj] at hu he ⊢
      rw [abs_le] at ht he ⊢
      constructor <;> linarith
    simp only [center,ite_eq_right hj,add_sub_add_right_eq_sub]
    linarith [hh j,enough h j,w.pos]
  constructor
  · intro j
    have he := abs_le.mp (h₂ j)
    refine ⟨fun u => u,?_⟩
    simp only [view]
    constructor <;> linarith [h₁ j]
  intro j
  have he := abs_le.mp (alike_center hh B j)
  refine ⟨fun u => u,?_⟩
  simp only [view]
  constructor <;> linarith [enough h j,w.pos]

end Width

end LongTails.Proofs.PowerMarginPanel
