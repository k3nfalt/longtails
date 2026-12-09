import LongTails.Proofs.BatchedOrderHardOracle
import LongTails.Setups.BatchedOrderConvexLower

open MeasureTheory OracleTemplate LongTails.Setups.BatchedOrderConvex
open LongTails.Proofs.BatchedOrderIndistinguishability

namespace LongTails.Proofs.BatchedOrderCap

open BatchedOrderHardOracle

lemma slope_scale (p : Params) (hB : 0 < p.B) {u : ℝ} (hu : 0 ≤ u) :
    2 * (8 * (p.B : ℝ) + 1) * u * (rareChance p.B hB : ℝ) ^ (1 / p.q.toReal) ≤
      18 * u * (p.B : ℝ) ^ (1 - p.q⁻¹.toReal) := by
  have hb : 1 ≤ (p.B : ℝ) := by exact_mod_cast hB
  have hb0 : 0 < (p.B : ℝ) := by positivity
  let a := 1 / p.q.toReal
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hw : (rareChance p.B hB : ℝ) ≤ (p.B : ℝ)⁻¹ := by
    change 1 / (4 * (p.B : ℝ)) ≤ _
    rw [← one_div]
    gcongr
    linarith
  have hexp : p.q⁻¹.toReal = a := by simp [a, one_div, ENNReal.toReal_inv]
  rw [hexp, Real.rpow_sub hb0, Real.rpow_one]
  calc
    _ ≤ 2 * (8 * (p.B : ℝ) + 1) * u * ((p.B : ℝ)⁻¹) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (rareChance p.B hB).property.1 hw ha) (by positivity)
    _ ≤ (18 * (p.B : ℝ)) * u * ((p.B : ℝ)⁻¹) ^ a := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (inv_nonneg.mpr hb0.le) _)
      apply mul_le_mul_of_nonneg_right _ hu
      linarith
    _ = _ := by rw [Real.inv_rpow hb0.le]; ring

lemma endpoint_mem (p : Params) (i : Fin p.d) (neg : Bool) :
    PiLp.single 2 i (if neg then -(p.R : ℝ) else (p.R : ℝ)) ∈
      Metric.closedBall (0 : Point p) p.R := by
  cases neg <;> simp [Metric.mem_closedBall, dist_zero_right, PiLp.norm_single, Real.norm_eq_abs]

lemma incompatible (p : Params) (hB : 0 < p.B) (i : Fin p.d) {u : ℝ} (hu : 0 ≤ u)
    (hgap : 4 * p.ε < u * p.R) (hε : 0 < p.ε) (hδ : p.δ < 1 / 2)
    {Ω : Type} [MeasurableSpace Ω] (out : Ω → Ball p) (P : ProbabilityMeasure Ω) :
    ¬ (spec.successful p (objective p i u false) out P ∧
       spec.successful p (objective p i u true) out P) := by
  rintro ⟨⟨_, low, hl, hPl⟩, ⟨hm, high, hh, hPh⟩⟩
  have hle := isMinOn_iff.mp hl _ (endpoint_mem p i false)
  have hhe := isMinOn_iff.mp hh _ (endpoint_mem p i true)
  simp only [Bool.false_eq_true, ↓reduceIte, objective, PiLp.single_eq_same] at hle hhe
  let E := fun (bit : Bool) (a : Ball p) =>
    {ω | objective p i u bit (out ω).val - objective p i u bit a.val ≤ p.ε}
  have hmcoord : Measurable (fun ω => (out ω).val i) :=
    ((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).measurable.comp hm
  have hE : MeasurableSet (E true high) :=
    measurableSet_le (((measurable_const.mul hmcoord).mul measurable_const).sub measurable_const)
      measurable_const
  have hP : (P : Measure Ω).real Set.univ <
      (P : Measure Ω).real (E false low) + (P : Measure Ω).real (E true high) := by
    rw [probReal_univ]
    change 1 - p.δ ≤ (P : Measure Ω).real (E false low) at hPl
    change 1 - p.δ ≤ (P : Measure Ω).real (E true high) at hPh
    linarith
  obtain ⟨ω, hlo, hhi⟩ := nonempty_inter_of_measureReal_lt_add hE (Set.subset_univ _) (Set.subset_univ _) hP
  change u * _ * meanSlope p.B false - _ ≤ p.ε at hlo
  change u * _ * meanSlope p.B true - _ ≤ p.ε at hhi
  unfold objective at hlo hhi
  have hlow := meanSlope_low hB
  have hhigh := meanSlope_high hB
  have hR : 0 ≤ u * (p.R : ℝ) := by positivity
  by_cases hx : 0 ≤ u * (out ω).val i
  · have hm0 := mul_nonneg hx (zero_le_one.trans hhigh)
    nlinarith [mul_nonneg hR (sub_nonneg.mpr hhigh)]
  · have hm0 := mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hx) (show meanSlope p.B false ≤ 0 by linarith)
    nlinarith [mul_nonneg hR (sub_nonneg.mpr hlow)]

lemma capped_failure (p : Params) (hp : regular p) (hδ : p.δ ≤ 1 / 8)
    (hL : 64 * p.ε ≤ p.L * p.R)
    (hcap : 256 * p.ε * (p.B : ℝ) ^ (1 - p.q⁻¹.toReal) ≤ p.G * p.R)
    (A : Algorithm (Query p) Reply (Ball p)) (b : Fin 1 → ℕ) :
    ∃ (f : Point p → ℝ) (o : Oracle (Query p) Reply), admissible p f o ∧
      ¬ spec.successful p f (fun s : A.Seed × ((k : ℕ) → o.Seed k) => execute o A b s.1 s.2)
        ⟨(A.law : Measure _).prod (o.law : Measure _), inferInstance⟩ := by
  obtain ⟨hd, hR, _, _, hq, hB, hε, _, _⟩ := hp
  have hR' : 0 < (p.R : ℝ) := by exact_mod_cast hR
  let i : Fin p.d := ⟨0, hd⟩
  let u := 8 * p.ε / p.R
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have huR : u * p.R = 8 * p.ε := div_mul_cancel₀ _ hR'.ne'
  have huL : 2 * u ≤ p.L := by
    apply le_of_mul_le_mul_right _ hR'
    nlinarith only [huR, hL, hε]
  have huG : 18 * u * (p.B : ℝ) ^ (1 - p.q⁻¹.toReal) ≤ p.G := by
    apply le_of_mul_le_mul_right _ hR'
    rw [show 18 * u * (p.B : ℝ) ^ (1 - p.q⁻¹.toReal) * p.R =
      18 * (u * p.R) * (p.B : ℝ) ^ (1 - p.q⁻¹.toReal) by ring, huR]
    nlinarith [mul_nonneg hε.le (Real.rpow_nonneg (Nat.cast_nonneg p.B) (1 - p.q⁻¹.toReal))]
  let P := BlumGladyshevTesting.stream (rareChance p.B hB)
  let O := orderOracle p P (loss p i u false)
  have hadm (bit : Bool) : admissible p (objective p i u bit) O := by
    have hh := admissible_hard p hB hq.le i hu huL ((slope_scale p hB hu).trans huG) bit
    cases bit
    · exact hh
    · simpa only [O, same_oracle p hB i u P] using hh
  let out := fun s : A.Seed × ((k : ℕ) → O.Seed k) => execute O A b s.1 s.2
  let law : ProbabilityMeasure (A.Seed × ((k : ℕ) → O.Seed k)) :=
    ⟨A.law.toMeasure.prod O.law.toMeasure, inferInstance⟩
  have h := incompatible p hB i hu (by linarith) hε (by linarith) out law
  by_cases hl : spec.successful p (objective p i u false) out law
  · exact ⟨_, O, hadm true, fun hh => h ⟨hl, hh⟩⟩
  · exact ⟨_, O, hadm false, hl⟩

end LongTails.Proofs.BatchedOrderCap
