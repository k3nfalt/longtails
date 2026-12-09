import LongTails.Proofs.BatchedOrderTesting
import LongTails.Setups.BatchedOrderConvex

open MeasureTheory OracleTemplate
open LongTails.Setups.BatchedOrderConvex

namespace LongTails.Proofs.BatchedOrderTestingExecution

open QuantileOracleLowerBound QuantileExecutionLowerBound QuantileShellOracle

lemma measurable_prefixTape {Ξ : Type} [MeasurableSpace Ξ] :
    Measurable (@prefixTape Ξ) :=
  Measurable.of_eval (fun k => Measurable.of_eval (fun j => measurable_pi_apply (k - j.val)))

lemma joint_preserving (p : Params) (A : Algorithm (Query p) Reply (Ball p))
    {Ξ : Type} [MeasurableSpace Ξ] (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ) :
    MeasurePreserving (Prod.map (id : A.Seed → A.Seed) prefixTape)
      (A.law.toMeasure.prod P.toMeasure)
      (A.law.toMeasure.prod (orderOracle p P loss).law.toMeasure) :=
  (MeasurePreserving.id _).prod ⟨measurable_prefixTape, rfl⟩

lemma raw_prefix (p : Params) (A : Algorithm (Query p) Reply (Ball p))
    {Ξ : Type} [MeasurableSpace Ξ] (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ)
    (n : ℕ) (a : A.Seed) (x y : ℕ → Ξ) (h : ∀ k < n, x k = y k) :
    execute (orderOracle p P loss) A (fun _ => n) a (prefixTape x) =
      execute (orderOracle p P loss) A (fun _ => n) a (prefixTape y) := by
  apply execute_prefix_congr
  intro k hk
  funext j
  exact h (k - j.val) (by omega)

lemma prefix_test {ι Ω : Type} [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [MeasurableSpace Ω] (ρ : ProbabilityMeasure Ω) (p q x : ι → ℝ)
    (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) (hps : ∑ i, p i = 1) (hqs : ∑ i, q i = 1)
    (hx : Measurable x) (n : ℕ) (T : Set (Ω × (ℕ → ℝ))) (hT : MeasurableSet T)
    (hpre : ∀ a ξ ζ, (∀ k < n, ξ k = ζ k) → ((a, ξ) ∈ T ↔ (a, ζ) ∈ T))
    {δ : ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8)
    (hn : n * (∑ i, (p i - q i) ^ 2 / q i) ≤ Real.log (1 / (2 * δ))) :
    ¬ (1 - δ ≤ (ρ.toMeasure.prod (Measure.infinitePi fun _ : ℕ => atomicMeasure p x)).real T ∧
      (ρ.toMeasure.prod (Measure.infinitePi fun _ : ℕ => atomicMeasure q x)).real T ≤ δ) := by
  classical
  let test := T.indicator (fun _ => (1 : ℝ))
  have htest : Measurable test := measurable_const.indicator hT
  have hprefix : ∀ a ξ ζ, (∀ k < n, ξ k = ζ k) → test (a, ξ) = test (a, ζ) := by
    intro a ξ ζ h
    simp only [test, Set.indicator_apply, hpre a ξ ζ h]
  let t := fun v : Fin n → ι => ∫ a, test (a, prefixFill (fun j => x (v j))) ∂ρ.toMeasure
  have hmem (s) : test s ∈ Set.Icc 0 1 := by
    by_cases h : s ∈ T <;> simp [test, h]

  have ht (v) : t v ∈ Set.Icc 0 1 := by
    have hm : Measurable (fun a => test (a, prefixFill (fun j => x (v j)))) :=
      htest.comp (measurable_id.prodMk measurable_const)
    have hi := Integrable.of_bound (μ := ρ.toMeasure) hm.aestronglyMeasurable 1
      (ae_of_all _ (fun a => by simpa [Real.norm_eq_abs, abs_of_nonneg (hmem _).1] using (hmem (a, _)).2))
    exact ⟨integral_nonneg (fun _ => (hmem _).1), by
      simpa [t] using integral_mono hi (integrable_const (1 : ℝ)) (fun _ => (hmem _).2)⟩
  have he (w : ι → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1) :
      (ρ.toMeasure.prod (Measure.infinitePi fun _ : ℕ => atomicMeasure w x)).real T =
        ∑ s, (∏ j, w (s j)) * t s := by
    let _ : IsProbabilityMeasure (atomicMeasure w x) := atomic_probability w x (fun i => (hw i).le) hs
    have hi : Integrable test (ρ.toMeasure.prod (Measure.infinitePi fun _ : ℕ => atomicMeasure w x)) :=
      (integrable_const _).indicator hT
    have h := (finite_observation_integral ρ w x hw hs hx n test htest hprefix hi).2
    simpa [test, t, integral_indicator hT, setIntegral_const, smul_eq_mul] using h
  rw [he p hp hps, he q hq hqs]
  exact BatchedOrderTesting.inconsistent_test p q hq hps hqs n t ht hδ hδ8 hn

end LongTails.Proofs.BatchedOrderTestingExecution
