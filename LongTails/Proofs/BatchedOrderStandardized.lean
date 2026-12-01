import LongTails.Proofs.BatchedOrderLargeMoments

open MeasureTheory ProbabilityTheory Finset

namespace LongTails.Proofs.BatchedOrderStandardized

open BatchedOrderMomentBounds BatchedOrderLargeMoments BatchedOrderNormal

lemma normal_scale {n : ℕ} {v : ℝ} (hu : (n : ℝ) * v = 1) :
    Real.sqrt ((n : ℝ) * v) = 1 ∧
      (n : ℝ) * (Real.sqrt v ^ 3 * Real.sqrt (n : ℝ)) = 1 := by
  have hn' : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have he : Real.sqrt (n : ℝ) * Real.sqrt v = 1 := by rw [← Real.sqrt_mul hn', hu, Real.sqrt_one]
  have h3 := congrArg (fun x : ℝ => x ^ 3) he
  constructor
  · simp [hu]
  · nlinarith only [h3, congrArg (fun x => x * (Real.sqrt v ^ 3 * Real.sqrt (n : ℝ))) (Real.sq_sqrt hn')]

lemma third_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h3 : MemLp (X 0) 3 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) {n : ℕ} (hn : 0 < n) {z : ℝ} (hz : 0 < z) (hz2 : z ≤ 2)
    (hc : 1008 * n * (∫ ω, |X 0 ω| ^ 3 ∂P) ≤ z)
    (hu : n * (∫ ω, X 0 ω ^ 2 ∂P) = 1) :
    P.real {ω | (∑ k ∈ range n, X k ω) ≤ -z} ≤ 1/2 - z/64 := by
  have hv' : n * Var[X 0; P] = 1 := by rwa [variance_of_integral_eq_zero (hm 0).aemeasurable h0]
  have hv : 0 < Var[X 0; P] := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) h]
  have hs := normal_scale hv'
  have h := sum_margin X hm hi hid h3 h0 hv hn hz.le hz2 (by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n)
    nlinarith only [hc, congrArg (fun x => z * x) hs.2])
  simp only [hs.1, div_one] at h
  linarith

lemma finite_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hid : ∀ k, IdentDistrib (X k) (X 0) P P) (h2 : MemLp (X 0) 2 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) {n : ℕ} (hn : 0 < n) {z q t : ℝ}
    (hz : 0 < z) (hz2 : z ≤ 2) (hq2 : 2 ≤ q) (ht : 0 < t) (htz : 4096 * t ≤ z)
    (hI : Integrable (fun ω => |X 0 ω| ^ q) P) (htI : n * (∫ ω, |X 0 ω| ^ q ∂P) ≤ t ^ q)
    (hu : n * (∫ ω, X 0 ω ^ 2 ∂P) = 1) :
    P.real {ω | (∑ k ∈ range n, X k ω) ≤ -z} ≤ 1/2 - z/64 := by
  have ht1 : t ≤ 1 := by linarith
  by_cases hq3 : q ≤ 3
  · apply fractional_sum X hm hi hid h2 h0 hn hz hz2 hq2 hq3 hI _ hu
    have htq : t ^ q ≤ t ^ (2 : ℕ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1 hq2
    nlinarith [mul_nonneg ht.le (show 0 ≤ 1 - 262144 / 4096 * t by linarith)]
  · have hq : 3 ≤ q := le_of_not_ge hq3
    have h3i : Integrable (fun ω => ‖X 0 ω‖ ^ (3 : ℝ)) P :=
      integrable_norm_rpow_of_le (hm 0).aestronglyMeasurable (by norm_num) (by linarith) hq hI
    have h3 : MemLp (X 0) 3 P :=
      (integrable_norm_rpow_iff (p := 3) (hm 0).aestronglyMeasurable (by norm_num) (by norm_num)).mp
        (by simpa using h3i)
    apply third_sum X hm hi hid h3 h0 hn hz hz2 _ hu
    have hs := integral_cubic_split (hm 0) ht hq hI
    have htk : t ^ (3-q) * t ^ q = t^3 := by rw [← Real.rpow_add ht, sub_add_cancel]; norm_num
    have hcube : t ^ 3 ≤ t := by nlinarith [mul_nonneg (mul_nonneg ht.le (sub_nonneg.mpr ht1)) (add_nonneg ht.le zero_le_one)]
    have h := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)
    have h' := mul_le_mul_of_nonneg_left htI (Real.rpow_nonneg ht.le (3-q))
    nlinarith only [h, h', htk, congrArg (fun x => t * x) hu, htz, hcube, ht.le]

end LongTails.Proofs.BatchedOrderStandardized
