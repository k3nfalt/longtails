import LongTails.Algorithms.StrongGrowthSplitAcceleration
import LongTails.Proofs.StochasticQuasarCleanupConfidence
import LongTails.Proofs.GapStrongGrowthMoments

open MeasureTheory
open scoped RealInnerProductSpace

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

noncomputable def batchMean (p : Params) (g : Space p → p.Ω → Space p) (x : Space p)
    (ξ : Fin (batch p) → p.Ω) : Space p :=
  (1/(batch p : ℝ)) • ∑ j, g x (ξ j)

noncomputable def pilotMean (p : Params) (g : Space p → p.Ω → Space p) (x : Space p)
    (ξ : Fin (groups p + 1) → Fin (batch p) → p.Ω) : Space p :=
  MultiplicativeRobustEstimator.medoid (fun i => batchMean p g x (ξ i))

lemma batchMean_moments (p : Params) {f : Space p → ℝ} {g : Space p → p.Ω → Space p}
    (μ : Measure p.Ω) [IsProbabilityMeasure μ]
    (hg : LongTails.Setups.GapSmoothStrongGrowth.IsStrongGrowthOracle μ f g p.ρ)
    (x : Space p) :
    let P := Measure.pi (fun _ : Fin (batch p) => μ)
    let m := batchMean p g x
    Measurable m ∧ Integrable m P ∧ (∫ ξ, m ξ ∂P) = gradient f x ∧
    Integrable (fun ξ => ‖m ξ - gradient f x‖^2) P ∧
    (∫ ξ, ‖m ξ - gradient f x‖^2 ∂P) ≤ (‖gradient f x‖/1024)^2 := by
  let P := Measure.pi (fun _ : Fin (batch p) => μ)
  let X := g x
  have hx : Measurable X := hg.measurable.comp (measurable_const.prodMk measurable_id)
  have hn : 0 < batch p := Nat.succ_pos _
  have hn' : (0 : ℝ) < batch p := by exact_mod_cast hn
  have hmeasure (j : Fin (batch p)) :
      MeasurePreserving (fun ξ : Fin (batch p) → p.Ω => ξ j) P μ :=
    measurePreserving_eval _ _
  have hi (j : Fin (batch p)) : Integrable (fun ξ : Fin (batch p) → p.Ω => X (ξ j)) P :=
    (hmeasure j).hasLaw.integrable_comp (hg.integrable x)
  have he (j : Fin (batch p)) : (∫ ξ : Fin (batch p) → p.Ω, X (ξ j) ∂P) = gradient f x :=
    ((hmeasure j).hasLaw.integral_comp (hg.integrable x).aestronglyMeasurable).trans (hg.unbiased x)
  have hvar := RobustGradient.finite_mean_variance hx (hg.integrable x) (gradient f x)
    (hg.integrable_variance x) (hg.unbiased x) _ hn
  dsimp only
  refine ⟨?_, ?_, ?_, hvar.1, ?_⟩
  · unfold batchMean
    exact ((Finset.measurable_sum Finset.univ fun (j : Fin (batch p)) _ =>
      hx.comp (measurable_pi_apply j)).const_smul (1/(batch p : ℝ)))
  · exact (integrable_finsetSum Finset.univ fun j _ => hi j).smul (1/(batch p : ℝ))
  · change (∫ ξ, (1/(batch p : ℝ)) • ∑ j, X (ξ j) ∂P) = _
    rw [integral_smul, integral_finsetSum _ (fun j _ => hi j)]
    simp [he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hn'.ne']
  · unfold batchMean
    rw [hvar.2]
    apply (div_le_iff₀ hn').mpr
    refine (hg.variance x).trans ?_
    have hb : (2:ℝ)^20 * p.ρ ≤ batch p := by
      unfold batch
      push_cast
      linarith [Nat.le_ceil ((2:ℝ)^20 * p.ρ)]
    nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg (‖gradient f x‖/1024)),
      sq_nonneg ‖gradient f x‖]

lemma pilot_failure (p : Params) {f : Space p → ℝ} {g : Space p → p.Ω → Space p}
    (μ : Measure p.Ω) [IsProbabilityMeasure μ]
    (hg : LongTails.Setups.GapSmoothStrongGrowth.IsStrongGrowthOracle μ f g p.ρ)
    (x : Space p) :
    let B := Measure.pi (fun _ : Fin (batch p) => μ)
    (Measure.pi (fun _ : Fin (groups p+1) => B))
      {ξ | ‖gradient f x‖/8 < ‖pilotMean p g x ξ-gradient f x‖} ≤
      ENNReal.ofReal ((1/2 : ℝ)^(groups p+1)) := by
  let B := Measure.pi (fun _ : Fin (batch p) => μ)
  let u := gradient f x
  obtain ⟨hm, _, _, hi, hv⟩ := batchMean_moments p μ hg x
  have hp : B.real {ξ | ‖u‖/48 < ‖batchMean p g x ξ-u‖} ≤ 1/256 := by
    by_cases hu : ‖u‖ = 0
    · have hz : (∫ ξ, ‖batchMean p g x ξ-u‖^2 ∂B) = 0 := by
        apply le_antisymm _ (integral_nonneg fun _ => sq_nonneg _)
        simpa only [u, B, show ‖gradient f x‖ = 0 from hu, zero_div, zero_pow (by decide : 2 ≠ 0)]
          using hv
      have he := (integral_eq_zero_iff_of_nonneg (fun ξ => sq_nonneg ‖batchMean p g x ξ-u‖) hi).mp hz
      have hz' : B {ξ | ‖u‖/48 < ‖batchMean p g x ξ-u‖} = 0 := by
        apply measure_mono_null (t := {ξ | ¬ ‖batchMean p g x ξ-u‖^2 = 0}) _ (ae_iff.mp he)
        intro ξ hξ heq
        change ‖u‖/48 < ‖batchMean p g x ξ-u‖ at hξ
        change ‖batchMean p g x ξ-u‖^2 = 0 at heq
        rw [hu, zero_div] at hξ
        exact (sq_pos_of_pos hξ).ne' heq
      simp [measureReal_def,hz']
    · have hpos := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
      have htail := RobustGradient.norm_tail_le_second_moment (X := fun ξ => batchMean p g x ξ-u)
        hi (show 0 < ‖u‖/48 by positivity) hv
      refine htail.trans ?_
      apply (div_le_iff₀ (sq_pos_of_pos (show 0 < ‖u‖/48 by positivity))).mpr
      change (‖u‖/1024)^2 ≤ _
      nlinarith [sq_nonneg ‖u‖]
  have hh := MultiplicativeRobustEstimator.medoid_failure_probability hm u
    (show 0 ≤ ‖u‖/48 by positivity) hp (groups p)
  simpa only [pilotMean, u, show 6*(‖gradient f x‖/48) = ‖gradient f x‖/8 by ring]
    using hh

end OracleTemplate.StrongGrowthSplit
