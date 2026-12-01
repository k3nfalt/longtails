import LongTails.Proofs.BatchedOrderCap
import LongTails.Proofs.BatchedOrderSparseLaws
import LongTails.Proofs.BatchedOrderTestingExecution

open MeasureTheory OracleTemplate LongTails.Setups.BatchedOrderConvex

namespace LongTails.Proofs.BatchedOrderStatistical

open BatchedOrderSparseLaws BatchedOrderTestingExecution QuantileOracleLowerBound QuantileShellOracle

noncomputable def linear (p : Params) (i : Fin p.d) (m : ℝ) (x : Point p) := m * x i

noncomputable def sampleLoss (p : Params) (i : Fin p.d) (c : ℝ) (x : Ball p) (z : ℝ) :=
  (c * x.val i) * tag z

noncomputable def stream (ν : ProbabilityMeasure ℝ) : ProbabilityMeasure (ℕ → ℝ) :=
  ⟨Measure.infinitePi fun _ : ℕ => ν.toMeasure, inferInstance⟩

lemma admissible_sparse (p : Params) (i : Fin p.d) {w a c : ℝ}
    (hw : 0 < w) (hw1 : w < 1) (ha : |a| ≤ w / 4) (hc : 0 ≤ c) (hq : 1 ≤ p.q)
    (hL : |c * (2 * a)| ≤ p.L) (hG : 2 * c * w ^ (1 / p.q.toReal) ≤ p.G) :
    admissible p (linear p i (c * (2 * a)))
      (orderOracle p (stream (marginal w a hw hw1 ha)) (sampleLoss p i c)) := by
  let ν := marginal w a hw hw1 ha
  have hcoord : Continuous (fun x : Ball p => x.val i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
  refine ⟨⟨convex_closedBall _ _, ?_⟩, ?_, ℝ, inferInstance, ν, stream ν, sampleLoss p i c,
    StochasticGeneralized.infinitePi_iid _, ?_, ?_, ?_, rfl⟩
  · intro x _ y _ b d _ _ _
    simp only [linear, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact le_of_eq (by ring)
  · intro x y
    have hd : |x.val i - y.val i| ≤ dist x y := PiLp.dist_apply_le x.val y.val i
    rw [linear, linear, ← mul_sub, abs_mul]
    exact mul_le_mul hL hd (abs_nonneg _) ((abs_nonneg _).trans hL)
  · exact (measurable_const.mul (hcoord.measurable.comp measurable_fst)).mul
      (measurable_tag.comp measurable_snd)
  · intro x
    refine ⟨integrable_atomic (threeTagWeights w a) atoms (sampleLoss p i c x), ?_⟩
    change (∫ z, (c * x.val i) * tag z ∂(marginal w a hw hw1 ha : Measure ℝ)) = _
    rw [integral_const_mul, average_tag hw hw1 ha, linear]
    ring
  · intro x y
    let A := c * (x.val i - y.val i)
    have hfun : (fun z => sampleLoss p i c x z - sampleLoss p i c y z -
        (linear p i (c * (2 * a)) x.val - linear p i (c * (2 * a)) y.val)) =
        A • (fun z => tag z - 2 * a) := by
      funext z
      dsimp [sampleLoss, linear, A]
      ring
    rw [hfun, eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
    have hh := centered_tag_norm ν.toMeasure hw hw1 ha (mass_nonzero hw hw1 ha) hq
    refine (mul_le_mul_right hh _).trans ?_
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hd : |x.val i - y.val i| ≤ dist x y := PiLp.dist_apply_le x.val y.val i
    have hG0 := (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hc) (Real.rpow_nonneg hw.le _)).trans hG
    calc
      _ = (2 * c * w ^ (1 / p.q.toReal)) * |x.val i - y.val i| := by
        simp only [A, abs_mul, abs_of_nonneg hc]
        ring
      _ ≤ _ := mul_le_mul hG hd (abs_nonneg _) hG0

lemma sign_probability (p : Params) (i : Fin p.d) {m : ℝ} (hgap : p.ε < |m| * p.R)
    {Ω : Type} [MeasurableSpace Ω] (out : Ω → Ball p) (P : ProbabilityMeasure Ω)
    (hs : spec.successful p (linear p i m) out P) :
    1 - p.δ ≤ P.toMeasure.real {ω | m * (out ω).val i < 0} := by
  obtain ⟨_, u, hmin, hsuccess⟩ := hs
  have he : linear p i m u.val ≤ -(|m| * p.R) := by
    by_cases hm : 0 ≤ m
    · have h := isMinOn_iff.mp hmin _ (BatchedOrderCap.endpoint_mem p i true)
      simpa [linear, abs_of_nonneg hm] using h
    · have h := isMinOn_iff.mp hmin _ (BatchedOrderCap.endpoint_mem p i false)
      simpa [linear, abs_of_nonpos (le_of_not_ge hm)] using h
  apply hsuccess.trans (measureReal_mono _ (measure_ne_top _ _))
  intro ω hω
  change m * (out ω).val i - linear p i m u.val ≤ p.ε at hω
  change m * (out ω).val i < 0
  linarith

lemma finite_failure (p : Params) (hp : regular p) (hδ8 : p.δ ≤ 1 / 8)
    {w a c : ℝ} (hw : 0 < w) (hw1 : w < 1) (ha : 0 < a) (haw : a ≤ w / 4)
    (hc : 0 < c) (hL : c * (2 * a) ≤ p.L) (hG : 2 * c * w ^ (1 / p.q.toReal) ≤ p.G)
    (hgap : p.ε < c * (2 * a) * p.R) (n : ℕ)
    (hn : n * (32 * a ^ 2 / w) ≤ Real.log (1 / (2 * p.δ)))
    (A : Algorithm (Query p) Reply (Ball p)) :
    ∃ (f : Point p → ℝ) (o : Oracle (Query p) Reply), admissible p f o ∧
      ¬ spec.successful p f (fun s : A.Seed × ((k : ℕ) → o.Seed k) =>
        execute o A (fun _ => n) s.1 s.2) ⟨A.law.toMeasure.prod o.law.toMeasure, inferInstance⟩ := by
  classical
  by_contra! hall
  obtain ⟨hd, _, _, _, hq, _, _, hδ, _⟩ := hp
  let i : Fin p.d := ⟨0, hd⟩
  let ans := sampleLoss p i c
  let O := fun ν : ProbabilityMeasure ℝ => orderOracle p (stream ν) ans
  let m := c * (2 * a)
  have hm : 0 < m := by dsimp [m]; positivity
  have habs : |a| ≤ w / 4 := by simpa [abs_of_pos ha] using haw
  let ν := marginal w a hw hw1 habs
  let ν' := marginal w (-a) hw hw1 (by simpa using habs)
  let law : ProbabilityMeasure ℝ → ProbabilityMeasure (A.Seed × ((k : ℕ) → Fin (k + 1) → ℝ)) :=
    fun v => ⟨A.law.toMeasure.prod ((stream v).map (@prefixTape ℝ)).toMeasure, inferInstance⟩
  let out := fun s : A.Seed × ((k : ℕ) → Fin (k + 1) → ℝ) =>
    execute (O ν) A (fun _ => n) s.1 s.2
  have plus : spec.successful p (linear p i m) out (law ν) :=
    hall _ _ (admissible_sparse p i hw hw1 habs hc.le hq.le (by simpa [abs_of_pos hm, m] using hL) hG)
  have minus : spec.successful p (linear p i (-m)) out (law ν') := by
    have h := hall _ _ (admissible_sparse p i hw hw1 (a := -a) (by simpa using habs) hc.le hq.le
      (by simpa [mul_neg, abs_of_pos hm, m] using hL) hG)
    have hout : out = fun s : A.Seed × ((k : ℕ) → Fin (k + 1) → ℝ) =>
        execute (O ν') A (fun _ => n) s.1 s.2 := by
      funext s
      unfold out execute executeWithTrace
      rfl
    rw [hout]
    change spec.successful p (linear p i (c * (2 * -a))) _ (law ν') at h
    rw [mul_neg, mul_neg] at h
    exact h
  let E := {s | (out s).val i < 0}
  let pull := Prod.map (id : A.Seed → A.Seed) (@prefixTape ℝ)
  let T := pull ⁻¹' E
  have hcoord : Measurable (fun s => (out s).val i) :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).measurable.comp plus.1
  have hE : MeasurableSet E := measurableSet_lt hcoord measurable_const
  have hmap (v : ProbabilityMeasure ℝ) : MeasurePreserving pull
      (A.law.toMeasure.prod (stream v).toMeasure) (law v).toMeasure :=
    joint_preserving p A (stream v) ans
  have he (v) := (hmap v).measureReal_preimage hE.nullMeasurableSet
  have ht : MeasurableSet T := (hmap ν).measurable hE
  have hpre : ∀ seed ξ ζ, (∀ k < n, ξ k = ζ k) → ((seed, ξ) ∈ T ↔ (seed, ζ) ∈ T) := by
    intro seed ξ ζ hh
    change (execute (O ν) A (fun _ => n) seed (prefixTape ξ)).val i < 0 ↔
      (execute (O ν) A (fun _ => n) seed (prefixTape ζ)).val i < 0
    rw [raw_prefix p A (stream ν) ans n seed ξ ζ hh]
  have h₁ : 1 - p.δ ≤ (law ν).toMeasure.real E := by
    have h := sign_probability p i (by simpa [abs_of_pos hm] using hgap) out (law ν) plus
    exact h.trans (measureReal_mono (fun ω hω => neg_of_mul_neg_right hω hm.le))
  have h₂ : (law ν').toMeasure.real E ≤ p.δ := by
    have h := sign_probability p i (m := -m) (by simpa [abs_of_pos hm] using hgap) out (law ν') minus
    have hs : {ω | -m * (out ω).val i < 0} ⊆ Eᶜ := by
      intro ω hω
      change ¬ (out ω).val i < 0
      change -m * (out ω).val i < 0 at hω
      exact not_lt.mpr (le_of_lt (pos_of_mul_neg_right hω (neg_nonpos.mpr hm.le)))
    have h' := h.trans (measureReal_mono hs)
    rw [probReal_compl_eq_one_sub hE] at h'
    linarith
  rw [← he ν] at h₁
  rw [← he ν'] at h₂
  exact prefix_test A.law (threeTagWeights w a) (threeTagWeights w (-a)) atoms
    (threeTagWeights_pos hw hw1 habs) (threeTagWeights_pos hw hw1 (by simpa using habs))
    (threeTagWeights_sum _ _) (threeTagWeights_sum _ _) (measurable_of_finite _) n T ht hpre hδ hδ8
    ((mul_le_mul_of_nonneg_left (threeTagWeights_chi hw habs) (Nat.cast_nonneg n)).trans hn) ⟨h₁, h₂⟩

end LongTails.Proofs.BatchedOrderStatistical
