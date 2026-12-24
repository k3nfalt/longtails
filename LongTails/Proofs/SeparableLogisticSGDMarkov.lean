import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable

open MeasureTheory

namespace LongTails.Proofs.SeparableLogisticSGDMarkov

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} [NeZero n]

noncomputable def hits (J : ℕ → Ω → Fin n) (S : Finset (Fin n)) (T : ℕ) (ω : Ω) : ℝ :=
  ∑ s ∈ Finset.range T, if J s ω ∈ S then 1 else 0

omit [MeasurableSpace Ω] [NeZero n] in
lemma hits_nonneg (J : ℕ → Ω → Fin n) (S : Finset (Fin n)) (T : ℕ) (ω : Ω) :
    0 ≤ hits J S T ω :=
  Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num

omit [NeZero n] in
lemma measurable_hits (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s)) (S : Finset (Fin n))
    (T : ℕ) : Measurable (hits J S T) := by
  unfold hits
  refine Finset.measurable_sum _ fun s _ => ?_
  exact Measurable.ite ((hJ s) (S.measurableSet)) measurable_const
    measurable_const

lemma integral_hits (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s))
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure)
    (S : Finset (Fin n)) (T : ℕ) :
    ∫ ω, hits J S T ω ∂P = T * (S.card / n) := by
  unfold hits
  rw [integral_finsetSum]
  · have hone (s : ℕ) : ∫ ω, (if J s ω ∈ S then (1 : ℝ) else 0) ∂P = S.card / n := by
      have hset : MeasurableSet (J s ⁻¹' (↑S : Set (Fin n))) :=
        (hJ s) (S.measurableSet)
      have h1 : (fun ω => if J s ω ∈ S then (1 : ℝ) else 0) =
          (J s ⁻¹' (↑S : Set (Fin n))).indicator 1 := by
        ext ω; simp [Set.indicator]
      rw [h1, integral_indicator_one hset]
      rw [Measure.real, show P (J s ⁻¹' (↑S : Set (Fin n))) = P.map (J s) ↑S by
        rw [Measure.map_apply (hJ s) (S.measurableSet)]]
      rw [hlaw s, PMF.toMeasure_apply_finset]
      simp [PMF.uniformOfFintype_apply, Finset.sum_const, Fintype.card_fin, ENNReal.toReal_mul,
        div_eq_mul_inv]
    simp only [hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · intro s _
    refine Integrable.of_bound (C := 1) ?_ ?_
    · exact (Measurable.ite ((hJ s) (S.measurableSet))
        measurable_const measurable_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun ω => by split_ifs <;> norm_num

omit [NeZero n] in
lemma integrable_hits (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s)) (S : Finset (Fin n))
    (T : ℕ) : Integrable (hits J S T) P := by
  refine Integrable.of_bound (C := T) (measurable_hits J hJ S T).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hits_nonneg J S T ω)]
  unfold hits
  calc (∑ s ∈ Finset.range T, if J s ω ∈ S then (1 : ℝ) else 0)
      ≤ ∑ s ∈ Finset.range T, (1 : ℝ) :=
        Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
    _ = T := by simp

lemma markov_contra (J : ℕ → Ω → Fin n) (hJ : ∀ s, Measurable (J s))
    (hlaw : ∀ s, P.map (J s) = (PMF.uniformOfFintype (Fin n)).toMeasure)
    (S : Finset (Fin n)) (T : ℕ) (X : Ω → ℝ) (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X P)
    {ε c : ℝ} (hε : 0 < ε) (hc : 0 < c) (hint : ∫ ω, X ω ∂P ≤ ε)
    (himp : ∀ ω, X ω < 2 * ε → c ≤ hits J S T ω) (hT : T * (S.card / n) < c / 2) : False := by
  have h1 := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hX0) hXi (2 * ε)
  have h2 := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall (hits_nonneg J S T)) (integrable_hits (P := P) J hJ S T) c
  rw [integral_hits (P := P) J hJ hlaw S T] at h2
  have hsub : {ω | X ω < 2 * ε} ⊆ {ω | c ≤ hits J S T ω} := fun ω h => himp ω h
  have hcompl : P.real {ω | 2 * ε ≤ X ω} + P.real {ω | X ω < 2 * ε} = 1 := by
    have : {ω | X ω < 2 * ε} = {ω | 2 * ε ≤ X ω}ᶜ := by ext ω; simp
    rw [this, measureReal_add_measureReal_compl₀]
    · simp
    · exact nullMeasurableSet_le aemeasurable_const hXi.aemeasurable
  have hmono : P.real {ω | X ω < 2 * ε} ≤ P.real {ω | c ≤ hits J S T ω} :=
    measureReal_mono hsub
  have ha : P.real {ω | 2 * ε ≤ X ω} ≤ 1 / 2 := by
    have : 2 * ε * P.real {x | 2 * ε ≤ X x} ≤ ε := h1.trans hint
    rw [div_eq_mul_inv, one_mul]
    nlinarith
  have hb : 1 / 2 ≤ P.real {ω | c ≤ hits J S T ω} := by linarith
  nlinarith

end LongTails.Proofs.SeparableLogisticSGDMarkov
