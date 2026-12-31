import LongTails.Proofs.PowerMarginPanelParts

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginErosion
open scoped Classical

variable {Ω ι : Type} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]

lemma distribute {f : Ω → ℝ} (hf : Light f) (w : ι → ℝ)
    {g : ι → Ω → ℝ} (hg : ∀ i, Light (g i)) :
    (∫ z, f z * ∑ i, w i*g i z ∂μ) = ∑ i, w i * ∫ z, f z * g i z ∂μ := by
  simp_rw [Finset.mul_sum,mul_left_comm (f _) (w _)]
  rw [integral_finsetSum _ fun i _ => (light_times hf (hg i)).integrable.const_mul _]
  simp_rw [integral_const_mul]

lemma combine {f : Ω → ℝ} (hf : Light f) (w : ι → ℝ)
    (S : ι → Set Ω) (hs : ∀ i, MeasurableSet (S i)) (a : ℝ)
    (h : ∀ z, (∑ i, if z ∈ S i then w i else 0) ≤ a) :
    (∑ i, w i * ∫ z in S i, f z ∂μ) ≤ a*∫ z, f z ∂μ := by
  simp_rw [←integral_indicator (hs _),←integral_const_mul]
  rw [←integral_finsetSum _ fun i _ => (hf.integrable.indicator (hs i)).const_mul _]
  refine integral_mono (integrable_finsetSum _ fun i _ =>
    (hf.integrable.indicator (hs i)).const_mul _) (hf.integrable.const_mul _) ?_
  intro z
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h z) (hf.pos z))
  rw [Finset.sum_mul]
  exact le_of_eq (sum_congr rfl fun i _ => by by_cases hi : z ∈ S i <;> simp [hi])

end LongTails.Proofs.PowerMarginPanel
