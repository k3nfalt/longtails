import LongTails.Proofs.PowerMarginErosionSlab
import LongTails.Proofs.PowerMarginErosionStrip

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

omit [BorelSpace E] in
lemma interval_cost {W Z : E → ℝ} {T : Set E} {r : ℝ} (hw : Light W) (hz : Light Z)
    (ht : MeasurableSet T) (h : ∀ x, W x-Z x = r*T.indicator W x) :
    (∫ x, W x ∂stdGaussian E) - (∫ x, Z x ∂stdGaussian E) =
    r*(∫ x in T, W x ∂stdGaussian E) := by
  rw [← integral_sub hw.integrable hz.integrable]
  simp_rw [h]
  rw [integral_const_mul,integral_indicator ht]

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C t : ℝ}

lemma Valid.across (hr : R.Valid L α m s z) (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C) (ht : 0 < t)
    (ih : ∀ v, ‖v‖ = 1 → ∀ y, (R.condition α v y).Price α p u C)
    {Q : Field ι E} (h : ℝ) (i : ι) :
    (∫ x in Q.strip h i, R.g α p x ∂stdGaussian E)*t^u ≤
      C*(t+∫ x in Q.strip h i, R.f p x ∂stdGaussian E) := by
  by_cases hi : Q.a i = 0
  · have he : Q.strip h i = ∅ := by
      ext x
      simp [strip,hi]
    rw [he,setIntegral_empty,setIntegral_empty,zero_mul,add_zero]
    exact mul_nonneg hC ht.le
  obtain ⟨v,hv,hv'⟩ := Q.strip_direction h i hi
  exact hr.slab hα hp hu hC hv (ih v hv) (Q.strip_meas h i) hv' ht

end Field
end LongTails.Proofs.PowerMarginErosion
