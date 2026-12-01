import LongTails.Proofs.BatchedOrderTruncation

open MeasureTheory ProbabilityTheory

namespace LongTails.Proofs.BatchedOrderMomentBounds

open BatchedOrderTruncation

lemma cubic_split {x t q : ℝ} (hx : 0 ≤ x) (ht : 0 < t) (hq : 3 ≤ q) :
    x ^ 3 ≤ t * x ^ 2 + t ^ (3 - q) * x ^ q := by
  rcases le_total x t with h | h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg x), mul_nonneg
      (Real.rpow_nonneg ht.le (3-q)) (Real.rpow_nonneg hx q)]
  · have hx0 := ht.trans_le h
    have he := Real.rpow_le_rpow_of_nonpos ht h (sub_nonpos.mpr hq)
    have h3 : x ^ (3 - q) * x ^ q = x ^ (3 : ℕ) := by
      rw [← Real.rpow_add hx0, sub_add_cancel]
      norm_num
    nlinarith [mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hx q),
      mul_nonneg ht.le (sq_nonneg x)]

lemma integral_cubic_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hm : Measurable X) {t q : ℝ} (ht : 0 < t) (hq : 3 ≤ q)
    (hI : Integrable (fun ω => |X ω| ^ q) P) :
    (∫ ω, |X ω| ^ 3 ∂P) ≤ t * (∫ ω, (X ω) ^ 2 ∂P) + t ^ (3-q) * (∫ ω, |X ω| ^ q ∂P) := by
  have h2 : Integrable (fun ω => ‖X ω‖ ^ (2 : ℝ)) P :=
    integrable_norm_rpow_of_le hm.aestronglyMeasurable (by norm_num) (by linarith) (by linarith) hI
  have h3 : Integrable (fun ω => ‖X ω‖ ^ (3 : ℝ)) P :=
    integrable_norm_rpow_of_le hm.aestronglyMeasurable (by norm_num) (by linarith) hq hI
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs] at h2
  have h3' : Integrable (fun ω => |X ω| ^ 3) P := by simpa [Real.norm_eq_abs] using h3
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (h2.const_mul t) (hI.const_mul _)]
  exact integral_mono h3' ((h2.const_mul _).add (hI.const_mul _)) (fun ω => by
    simpa only [sq_abs] using cubic_split (abs_nonneg (X ω)) ht hq)

lemma loss_of_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hm : Measurable X) (hX : MemLp X 2 P) {q : ℝ} (hq : 2 ≤ q)
    (hI : Integrable (fun ω => |X ω| ^ q) P) :
    (∫ ω, (X ω) ^ 2 ∂P) - (∫ ω, |X ω| ^ q ∂P) - (∫ ω, trim (X ω) ∂P) ^ 2 ≤
      Var[fun ω => trim (X ω); P] := by
  have hY := trim_lp (P := P) hm 2
  have hsub : Integrable (fun ω => (X ω) ^ 2 - trim (X ω) ^ 2) P :=
    hX.integrable_sq.sub hY.integrable_sq
  have hle (ω : Ω) : (X ω) ^ 2 - trim (X ω) ^ 2 ≤ |X ω| ^ q := by
    by_cases h : |X ω| ≤ 1
    · simp [trim, h, Real.rpow_nonneg]
    · have ht := tail_power (X ω) (r := 2) (by norm_num) hq
      simpa [trim, h] using ht
  have h := integral_mono hsub hI hle
  rw [integral_sub hX.integrable_sq hY.integrable_sq] at h
  rw [variance_eq_sub hY]
  change _ ≤ (∫ ω, trim (X ω) ^ 2 ∂P) - _
  linarith

lemma centered_cubic (x m : ℝ) : |x - m| ^ 3 ≤ 4 * (|x| ^ 3 + |m| ^ 3) := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_sub x m) 3
  nlinarith [mul_nonneg (add_nonneg (abs_nonneg x) (abs_nonneg m)) (sq_nonneg (|x| - |m|))]

end LongTails.Proofs.BatchedOrderMomentBounds
