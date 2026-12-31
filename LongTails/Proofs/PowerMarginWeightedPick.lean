import LongTails.Proofs.PowerMarginObserve

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

namespace Grid

variable (B : Grid d) (Q : Request n d) (A : Space d →L[ℝ] Space d) (ht : 0 < τ) (M : Model)

variable {α : Type} [Fintype α] {B} {k : ℕ} (w : α → ℝ)

lemma Stable.choose (H : B.Stable k) (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j ≤ 1)
    {f : α → B.E → ℝ} (hi : ∀ j, Integrable (f j) (stdGaussian B.E))
    (hb : ∀ j x, f j x ≤ ‖B.direction x‖)
    (ha : ∀ j, 0 < w j → -(1/32:ℝ) ≤ ∫ x, f j x ∂stdGaussian B.E) :
    ∃ x, B.Fit x ∧ -(1/16:ℝ) ≤ ∑ j, w j*f j x := by
  have hh (j) (_ : j ∈ univ) := (hi j).const_mul (w j)
  refine H.extract (integrable_finsetSum _ hh) ?_ ?_
  · intro x
    exact (sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hb j x) (hw j))).trans
      (by rw [←sum_mul]; exact mul_le_of_le_one_left (norm_nonneg _) hs)
  rw [integral_finsetSum _ hh]
  simp_rw [integral_const_mul]
  calc
    _ ≤ ∑ j, w j * -(1/32:ℝ) := by rw [← sum_mul]; linarith only [hs]
    _ ≤ _ := by
      refine sum_le_sum fun j _ => ?_
      rcases (hw j).eq_or_lt with h|h
      · rw [← h,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (ha j h) h.le

lemma select {V : α → Prop} [DecidablePred V] (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1)
    (hb : (∑ j, if V j then w j else 0) ≤ 1/16) :
    ∃ v : α → ℝ, (∀ j, 0 ≤ v j) ∧ (∀ j, v j ≤ w j) ∧ (∀ j, 0 < v j → ¬V j) ∧
      15/16 ≤ (∑ j, v j) ∧ ∑ j, v j ≤ 1 := by
  let v (j) := if V j then 0 else w j
  have he : (∑ j, v j) + (∑ j, if V j then w j else 0) = 1 := by
    rw [←sum_add_distrib,←hs]
    exact sum_congr rfl fun j _ => by unfold v; split <;> simp
  have hh : ∀ j, v j ≤ w j := by intro j; unfold v; split; exact hw _; exact le_rfl
  refine ⟨v,fun j => ?_,hh,fun j hj ht => ?_,by linarith only [he,hb],
    (sum_le_sum (fun j _ => hh j)).trans_eq hs⟩
  · unfold v; split; exact le_rfl; exact hw j
  simp [v,ht] at hj

end Grid

end LongTails.Proofs.PowerMarginBackdrop
