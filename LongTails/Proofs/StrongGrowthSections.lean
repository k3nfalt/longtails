import LongTails.Proofs.HighProbabilityAdapted

open MeasureTheory

noncomputable section

namespace LongTails.Proofs.StrongGrowthSections

lemma section_integral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Set (X × Y)} (hD : MeasurableSet D) :
    Integrable (fun x => ν.real (Prod.mk x ⁻¹' D)) μ ∧
      (∫ x, ν.real (Prod.mk x ⁻¹' D) ∂μ) = (μ.prod ν).real D := by
  have hi : Integrable (D.indicator (fun _ => (1 : ℝ))) (μ.prod ν) :=
    (integrable_const _).indicator hD
  have he (x : X) : ν.real (Prod.mk x ⁻¹' D) =
      ∫ y, D.indicator (fun _ => (1 : ℝ)) (x, y) ∂ν := by
    rw [← integral_indicator_one (measurable_prodMk_left hD)]
    apply integral_congr_ae
    filter_upwards with y
    by_cases h : y ∈ Prod.mk x ⁻¹' D
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (x, y) ∈ D from h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (x, y) ∉ D from h)]
  simp_rw [he]
  rw [← integral_prod _ hi, integral_indicator_const _ hD, smul_eq_mul, mul_one]
  exact ⟨hi.integral_prod_left, rfl⟩

lemma combine {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D : Set (X × Y)} (hD : MeasurableSet D) {A : Set X} {a b : ℝ}
    (ha : μ.real A ≤ a) (hb : 0 ≤ b)
    (h : ∀ x ∉ A, ν.real (Prod.mk x ⁻¹' D) ≤ b) :
    (μ.prod ν).real D ≤ a + b := by
  obtain ⟨hi, he⟩ := section_integral μ ν hD
  have hm := measurableSet_toMeasurable μ A
  have hi' := (integrable_const (μ := μ) (1 : ℝ)).indicator hm
  rw [← he]
  apply le_trans (integral_mono hi (hi'.add (integrable_const b)) ?_)
  · simp only [Pi.add_apply]
    rw [integral_add hi' (integrable_const b), integral_indicator_const _ hm,
      integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one]
    simpa [measureReal_def] using add_le_add_left ha b
  intro x
  by_cases hx : x ∈ toMeasurable μ A
  · simp only [Pi.add_apply, Set.indicator_of_mem hx]
    exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans (le_add_of_nonneg_right hb)
  · simp only [Pi.add_apply, Set.indicator_of_notMem hx, zero_add]
    exact h x (mt (Set.mem_of_subset_of_mem (subset_toMeasurable μ A)) hx)

end LongTails.Proofs.StrongGrowthSections
