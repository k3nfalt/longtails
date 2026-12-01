import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory

namespace LongTails.Proofs.BatchedOrderTruncation

noncomputable def trim (x : ℝ) : ℝ := if |x| ≤ 1 then x else 0

lemma measurable_trim : Measurable trim :=
  measurable_id.ite (measurableSet_le continuous_abs.measurable measurable_const) measurable_const

lemma abs_trim (x : ℝ) : |trim x| ≤ 1 := by
  unfold trim
  split_ifs with h
  · exact h
  · norm_num

lemma trim_lp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (q : ENNReal) : MemLp (fun ω => trim (X ω)) q P :=
  MemLp.of_bound (measurable_trim.comp hX).aestronglyMeasurable 1 (ae_of_all _ (fun ω => abs_trim (X ω)))

lemma body_power (x : ℝ) {r q : ℝ} (hq : 0 ≤ q) (hqr : q ≤ r) (hr : 0 < r) :
    |trim x| ^ r ≤ |x| ^ q := by
  by_cases h : |x| ≤ 1
  · simpa [trim, h] using Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg x) h hq hqr
  · simp [trim, h, Real.zero_rpow hr.ne', Real.rpow_nonneg]

lemma tail_power (x : ℝ) {r q : ℝ} (hr : 0 < r) (hrq : r ≤ q) :
    |x - trim x| ^ r ≤ |x| ^ q := by
  by_cases h : |x| ≤ 1
  · simp [trim, h, Real.zero_rpow hr.ne', Real.rpow_nonneg]
  · simpa [trim, h] using Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hrq

lemma tail_probability {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {q : ℝ} (hq : 0 ≤ q)
    (hI : Integrable (fun ω => |X ω| ^ q) P) :
    P.real {ω | 1 < |X ω|} ≤ ∫ ω, |X ω| ^ q ∂P := by
  let S := {ω | 1 < |X ω|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const (continuous_abs.measurable.comp hX)
  have h := integral_mono ((integrable_const (1 : ℝ)).indicator hS) hI (fun ω => by
    by_cases hω : ω ∈ S
    · simpa [Set.indicator_of_mem hω] using Real.one_le_rpow (le_of_lt hω) hq
    · simp [Set.indicator_of_notMem hω, Real.rpow_nonneg])
  simpa [integral_indicator hS, setIntegral_const, smul_eq_mul, S] using h

lemma mean_trim {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) (hXi : Integrable X P) (h0 : ∫ ω, X ω ∂P = 0)
    {q : ℝ} (hq : 1 ≤ q) (hI : Integrable (fun ω => |X ω| ^ q) P) :
    |∫ ω, trim (X ω) ∂P| ≤ ∫ ω, |X ω| ^ q ∂P := by
  have hT := (trim_lp (P := P) hX 1).integrable le_rfl
  have h := norm_integral_le_integral_norm (μ := P) (fun ω => X ω - trim (X ω))
  rw [integral_sub hXi hT, h0, zero_sub, norm_neg, Real.norm_eq_abs] at h
  exact h.trans (integral_mono (hXi.sub hT).norm hI (fun ω => by
    simpa [Real.norm_eq_abs] using tail_power (X ω) (r := 1) zero_lt_one hq))

lemma body_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {q : ℝ} {k : ℕ} (hq : 0 ≤ q) (hqk : q ≤ k)
    (hk : 0 < k) (hI : Integrable (fun ω => |X ω| ^ q) P) :
    (∫ ω, |trim (X ω)| ^ k ∂P) ≤ ∫ ω, |X ω| ^ q ∂P := by
  have hi := (trim_lp (P := P) hX (k : ENNReal)).integrable_norm_pow (by exact_mod_cast hk.ne')
  apply integral_mono hi hI
  intro ω
  simpa using body_power (X ω) hq hqk (Nat.cast_pos.mpr hk)

lemma trimmed_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : Measurable X) {q : ℝ} (hq : 0 ≤ q) (hq2 : q ≤ 2)
    (hI : Integrable (fun ω => |X ω| ^ q) P) :
    Var[fun ω => trim (X ω); P] ≤ ∫ ω, |X ω| ^ q ∂P := by
  rw [variance_eq_sub (trim_lp hX 2)]
  have h := body_moment (k := 2) hX hq (by exact_mod_cast hq2) (by decide) hI
  simp only [sq_abs] at h
  exact (sub_le_self _ (sq_nonneg _)).trans h

end LongTails.Proofs.BatchedOrderTruncation
