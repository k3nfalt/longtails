import LongTails.Proofs.PowerMarginLink
import LongTails.Proofs.DuelingSignOracle
import LongTails.TemplateLowerBound

open MeasureTheory OracleTemplate
open scoped unitInterval
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)
open LongTails.Proofs.DuelingTestingExecution

namespace LongTails.Proofs.PowerMarginExecution

open PowerMarginLink DuelingBinaryTesting

variable {p : Params} {Θ : Type} [Fintype Θ]

noncomputable def chance (hψ : Transfer p (power p)) (f : Point p.d → ℝ)
    (z : Ball p.d × Ball p.d) : I :=
  ⟨(1+power p (f z.1.val - f z.2.val))/2, by
    obtain ⟨hl, hu⟩ := abs_le.mp (hψ.bounded (f z.1.val - f z.2.val))
    constructor <;> linarith⟩

lemma power_measurable (p : Params) : Measurable (power p) := by
  unfold power
  apply Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
  · apply Measurable.ite (measurableSet_lt measurable_id measurable_const) <;> fun_prop
  · exact measurable_const

lemma canonical (hp : parameterRange p) (hf : ∃ ψ, Transfer p ψ) : Transfer p (power p) := by
  have hv := hp
  obtain ⟨_, ⟨hβ, _⟩, hκ, hK, ⟨hr, _⟩, ⟨hz, _⟩, _⟩ := hp
  obtain ⟨hcap, hk⟩ := (feasible_iff hv).mp hf
  exact power_transfer hβ hκ hK hr hz hcap hk

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma admissible (hψ : Transfer p (power p)) {f : Point p.d → ℝ}
    (hc : ConvexOn ℝ (Ball p.d) f) (hl : LipschitzOnWith p.G f (Ball p.d)) :
    spec.admissible p f (oracle (chance hψ f)) := by
  have hm : Measurable (fun x : Ball p.d => f x.val) :=
    hl.continuousOn.domRestrict.measurable
  have hh : Measurable (chance hψ f) := by
    apply Measurable.subtype_mk
    exact (measurable_const.add ((power_measurable p).comp
      ((hm.comp measurable_fst).sub (hm.comp measurable_snd)))).div_const _
  refine ⟨hc, hl, power p, hψ, I, inferInstance, ⟨volume, inferInstance⟩, uniforms,
    fun z u => bit (chance hψ f z) u, StochasticGeneralized.infinitePi_iid volume, ?_, ?_, rfl⟩
  · change Measurable (fun v : (Ball p.d × Ball p.d) × I => bit (chance hψ f v.1) v.2)
    unfold bit
    apply measurable_to_bool
    simp only [Set.preimage, Set.mem_singleton_iff, decide_eq_true_eq]
    exact measurableSet_le measurable_snd (hh.comp measurable_fst)
  · intro z
    change (∫ u : I, if bit (chance hψ f z) u then (1:ℝ) else -1) = _
    rw [integral_bit]
    unfold mix chance
    ring

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace in
lemma weighted_failure {r b c : ℝ} (hr : 0 < r) (hb : b < c) (hc : c*r = r-1)
    (w : Θ → ℝ) (hw : ∀ θ, 0 ≤ w θ) (hn : 0 < ∑ θ, w θ) (hp : parameterRange p) (hψ : Transfer p (power p))
    (f : Θ → Point p.d → ℝ) (z : Θ → Ball p.d) (test : Θ → Ball p.d → Bool)
    (hm : ∀ θ, Measurable (test θ))
    (hgap : ∀ θ x, test θ x = false → r*p.ε ≤ f θ x.val - f θ (z θ).val)
    (A : Algorithm (Ball p.d × Ball p.d) Bool (Ball p.d)) (n : ℕ)
    (ha : ∀ s, (∑ θ, w θ * acceptance A.update (fun t => (chance hψ (f θ) (A.query t).2 : ℝ))
      (fun t => test θ (A.output t)) n (A.initial s)) ≤ (∑ θ, w θ) * b) :
    ∃ θ, ¬spec.successful p (f θ)
      (fun s : A.Seed × (ℕ → I) => execute (oracle (chance hψ (f θ))) A (fun _ => n) s.1 s.2)
      ⟨(A.law : Measure _).prod (uniforms : Measure (ℕ → I)), inferInstance⟩ := by
  classical
  by_contra! all
  have hε : 0 < p.ε := hp.2.2.2.2.2.2
  let P := (A.law : Measure A.Seed).prod (uniforms : Measure (ℕ → I))
  let out (θ : Θ) (s : A.Seed × (ℕ → I)) :=
    execute (oracle (chance hψ (f θ))) A (fun _ => n) s.1 s.2
  let pass (θ : Θ) (s : A.Seed × (ℕ → I)) := if test θ (out θ s) then (1:ℝ) else 0
  let total (s : A.Seed × (ℕ → I)) := ∑ θ, w θ * pass θ s
  have hi (θ : Θ) : Integrable (pass θ) P := by
    have ho : Measurable (out θ) := (all θ).1
    exact Integrable.of_bound (Measurable.ite (measurableSet_eq_fun
      ((hm θ).comp ho) (measurable_const (a := true))) measurable_const
      measurable_const).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun _ => by unfold pass; split <;> norm_num)
  have hl (θ : Θ) : c ≤ ∫ s, pass θ s ∂P := by
    obtain ⟨u, hu, hiu, hpr⟩ := (all θ).2
    let gap := fun s => f θ (out θ s).val - f θ u.val
    change Integrable gap P at hiu
    change (∫ s, gap s ∂P) ≤ p.ε at hpr
    have hb (s) : r*p.ε * (1-pass θ s) ≤ gap s := by
      unfold pass gap
      split
      · simpa using (show f θ u.val ≤ f θ (out θ s).val from hu (out θ s).property)
      next he =>
        have hz : f θ u.val ≤ f θ (z θ).val := hu (z θ).property
        linarith only [hz, hgap θ (out θ s) (Bool.eq_false_iff.mpr he)]
    have hh := integral_mono (((integrable_const 1).sub (hi θ)).const_mul (r*p.ε)) hiu hb
    change (∫ s, r*p.ε*(1-pass θ s) ∂P) ≤ _ at hh
    rw [integral_const_mul, integral_sub (integrable_const _) (hi θ)] at hh
    simp only [integral_const, probReal_univ, one_smul] at hh
    apply le_of_mul_le_mul_left _ (mul_pos hr hε)
    linarith only [hh,hpr,congrArg (fun x => x*p.ε) hc]
  have ht : Integrable total P := integrable_finsetSum _ fun θ _ => (hi θ).const_mul (w θ)
  have hsum : (∑ θ, w θ) * c ≤ ∫ s, total s ∂P := by
    unfold total
    rw [integral_finsetSum _ (fun θ _ => (hi θ).const_mul (w θ))]
    simp_rw [integral_const_mul]
    simpa only [← Finset.sum_mul, div_eq_mul_inv, one_mul] using Finset.sum_le_sum (s := Finset.univ)
      (fun θ _ => mul_le_mul_of_nonneg_left (hl θ) (hw θ))
  have hu (a : A.Seed) : (∫ ξ, total (a,ξ) ∂(uniforms : Measure _)) ≤ (∑ θ, w θ) * b := by
    have hread θ ξ : pass θ (a,ξ) =
        readout A.update (fun t => chance hψ (f θ) (A.query t).2)
          (fun t => test θ (A.output t)) n (A.initial a) ξ :=
      execute_readout _ _ _ _ _ _
    have his θ : Integrable (fun ξ => pass θ (a,ξ)) (uniforms : Measure _) := by
      simp_rw [hread]
      refine Integrable.of_bound (readout_measurable _ _ _ _ _).aestronglyMeasurable 1 ?_
      filter_upwards [] with ξ
      rw [Real.norm_eq_abs]
      exact (abs_of_nonneg (readout_mem _ _ _ _ _ ξ).1).le.trans (readout_mem _ _ _ _ _ ξ).2
    unfold total
    rw [integral_finsetSum _ (fun θ _ => (his θ).const_mul (w θ))]
    simp_rw [integral_const_mul, hread, readout_integral]
    exact ha a
  have hh := integral_mono ht.integral_prod_left (integrable_const ((∑ θ, w θ) * b)) hu
  rw [← integral_prod _ ht, integral_const, probReal_univ, one_smul] at hh
  exact (not_le.mpr (mul_lt_mul_of_pos_left hb hn)) (hsum.trans hh)

end LongTails.Proofs.PowerMarginExecution
