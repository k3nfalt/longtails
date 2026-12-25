import LongTails.Algorithms.StrongGrowthConfidence
import LongTails.Proofs.AffineGradientEstimator
import LongTails.Proofs.AdaptivePilotConfidence
import LongTails.Proofs.SublevelPLBlocks
import LongTails.Proofs.RobustPilotConfidence

open MeasureTheory ProbabilityTheory

namespace LongTails.Proofs.StrongGrowthEstimate

open OracleTemplate RobustGradient SublevelRobustGradient

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
  {p : Measure Ω} [IsProbabilityMeasure p]

open LongTails.Algorithms.StrongGrowthConfidence

omit [CompleteSpace E] in
lemma measurable_estimate (ε : ℝ) (k b : ℕ) : Measurable (estimate (E := E) ε k b) := by
  apply (AffineGradient.measurable_center (E := E) (ε / 64) k).comp
    (f := fun v => (1 / 64, blockMean k b v))
  exact measurable_const.prodMk (Measurable.of_eval fun i =>
    (Finset.measurable_sum _ fun j _ => measurable_pi_apply (finProdFinEquiv (i, j))).const_smul _)

lemma estimate_tail {V : Ω → E} (hV : Measurable V) (hVi : Integrable V p) (u : E)
    (hvi : Integrable (fun ω => ‖V ω - u‖ ^ 2) p) (hmean : (∫ ω, V ω ∂p) = u)
    {B ε θ : ℝ} (hvar : (∫ ω, ‖V ω - u‖ ^ 2 ∂p) ≤ B * ‖u‖ ^ 2)
    (hε : 0 < ε) (hθ : 0 < θ) (hθ' : θ ≤ 1)
    {r : ℕ} (hr : 0 < r) (ht : 2 ^ 18 * B ≤ r * θ) (k : ℕ) :
    (Measure.pi fun _ : Fin (k * r) => p).real
      {v | (‖u‖ + ε / 64) / 16 < ‖estimate ε k r (fun j => V (v j)) - u‖} ≤
      (2 * Real.sqrt θ) ^ k := by
  classical
  let ρ := (1 / 64 : ℝ) * (‖u‖ + ε / 64) / 8
  let A : Set (Fin r → Ω) := {ζ | ρ < ‖(1 / (r : ℝ)) • ∑ l : Fin r, V (ζ l) - u‖}
  have hAm : MeasurableSet A := by
    refine measurableSet_lt measurable_const ?_
    exact (((Finset.measurable_sum _ fun l _ => hV.comp (measurable_pi_apply l)).const_smul _).sub_const
      u).norm
  have hpA : (Measure.pi fun _ : Fin r => p).real A ≤ θ := by
    have hv := finite_mean_variance (P := p) hV hVi u hvi hmean r hr
    have hρ : 0 < ρ := by unfold ρ; positivity
    have h := norm_tail_le_second_moment (P := Measure.pi fun _ : Fin r => p)
      (X := fun ζ : Fin r → Ω => (1 / (r : ℝ)) • ∑ l : Fin r, V (ζ l) - u) hv.1 hρ
      (v := B * ‖u‖ ^ 2 / r) (by rw [hv.2]; exact div_le_div_of_nonneg_right hvar (by positivity))
    refine h.trans ?_
    rw [div_le_iff₀ (by positivity), div_le_iff₀ (by positivity)]
    have hu : ‖u‖ ^ 2 ≤ (‖u‖ + ε / 64) ^ 2 := by gcongr; linarith
    unfold ρ
    nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg ‖u‖),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ (r : ℝ) * θ by positivity)]
  have hmaj := majority_failure_probability_le (P := Measure.pi fun _ : Fin r => p)
    hAm hθ hθ' hpA k
  apply ENNReal.toReal_le_of_le_ofReal (by positivity)
  have hpres := reindex_preserving p k r
  have hsub : {v : Fin (k * r) → Ω | (‖u‖ + ε / 64) / 16 < ‖estimate ε k r (fun j => V (v j)) - u‖} ⊆
      reindex k r ⁻¹' {ζ | k ≤ 2 * (Finset.univ.filter (fun i => ζ i ∈ A)).card} := by
    intro v hv
    simp only [Set.mem_ofPred_eq, Set.mem_preimage] at hv ⊢
    by_contra hcon
    push Not at hcon
    have hgood : k < 2 * (Finset.univ.filter (fun i =>
        ‖blockMean k r (fun j => V (v j)) i - u‖ ≤ ρ)).card := by
      have hpart := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin k))) (fun i => reindex k r v i ∈ A)
      have hneg : (Finset.univ.filter (fun i => ¬ reindex k r v i ∈ A)) =
          Finset.univ.filter (fun i => ‖blockMean k r (fun j => V (v j)) i - u‖ ≤ ρ) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, Set.mem_ofPred_eq, not_lt]
        rw [blockMean_eq]
        rfl
      rw [hneg, Finset.card_univ, Fintype.card_fin] at hpart
      omega
    have ha := AffineGradient.center_accuracy (ν := ε / 64) (α := 1 / 64)
      (by positivity) (by norm_num) (by norm_num) (blockMean k r (fun j => V (v j))) u hgood
    unfold estimate at hv
    linarith [norm_nonneg u]
  calc (Measure.pi fun _ : Fin (k * r) => p) {v | (‖u‖ + ε / 64) / 16 < ‖estimate ε k r (fun j => V (v j)) - u‖} ≤
      (Measure.pi fun _ : Fin (k * r) => p)
        (reindex k r ⁻¹' {ζ | k ≤ 2 * (Finset.univ.filter (fun i => ζ i ∈ A)).card}) :=
        measure_mono hsub
    _ = (Measure.pi fun _ : Fin k => Measure.pi fun _ : Fin r => p)
        {ζ | k ≤ 2 * (Finset.univ.filter (fun i => ζ i ∈ A)).card} := by
        have hcard : Measurable (fun ζ : Fin k → (Fin r → Ω) =>
            (Finset.univ.filter (fun i => ζ i ∈ A)).card) := by
          simp only [Finset.card_filter]
          exact Finset.measurable_sum _ fun i _ =>
            Measurable.ite (hAm.preimage (measurable_pi_apply i)) measurable_const measurable_const
        have hset : MeasurableSet {ζ : Fin k → (Fin r → Ω) |
            k ≤ 2 * (Finset.univ.filter (fun i => ζ i ∈ A)).card} :=
          hcard (MeasurableSet.of_discrete (s := {n : ℕ | k ≤ 2 * n}))
        exact hpres.measure_preimage hset.nullMeasurableSet
    _ ≤ ENNReal.ofReal ((2 * Real.sqrt θ) ^ k) := hmaj

end LongTails.Proofs.StrongGrowthEstimate
