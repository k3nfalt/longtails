import LongTails.Proofs.BatchedOrderStandardized
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

open MeasureTheory ProbabilityTheory

namespace LongTails.Proofs.BatchedOrderMomentScale

lemma moment_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hm : Measurable X) {q : ENNReal} (hq : q ≠ 0) (hfin : q ≠ ⊤)
    {G : ℝ} (hG : 0 ≤ G) (hn : eLpNorm X q P ≤ ENNReal.ofReal G) :
    (∫ ω, |X ω| ^ q.toReal ∂P) ≤ G ^ q.toReal := by
  have hv := ENNReal.toReal_le_of_le_ofReal hG hn
  rw [toReal_eLpNorm, lpNorm_eq_integral_norm_rpow_toReal hq hfin hm.aestronglyMeasurable] at hv
  have hqpos := ENNReal.toReal_pos hq hfin
  have hI : 0 ≤ ∫ ω, ‖X ω‖ ^ q.toReal ∂P := integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hI _) hv hqpos.le
  rw [Real.rpow_inv_rpow hI hqpos.ne'] at h
  exact h

lemma scaled_moment {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hm : Measurable X) {q : ENNReal} (hq : q ≠ 0) (hfin : q ≠ ⊤)
    {G t : ℝ} (hG : 0 ≤ G) (ht : 0 < t) (hn : eLpNorm X q P ≤ ENNReal.ofReal G) :
    (∫ ω, |X ω / t| ^ q.toReal ∂P) ≤ (G / t) ^ q.toReal := by
  have he ω : |X ω / t| ^ q.toReal = t⁻¹ ^ q.toReal * |X ω| ^ q.toReal := by
    rw [abs_div, abs_of_pos ht, div_eq_mul_inv, Real.mul_rpow (abs_nonneg _) (inv_nonneg.mpr ht.le), mul_comm]
  simp_rw [he]
  rw [integral_const_mul, div_eq_mul_inv, Real.mul_rpow hG (inv_nonneg.mpr ht.le), mul_comm (G ^ q.toReal)]
  exact mul_le_mul_of_nonneg_left (moment_bound hm hq hfin hG hn) (Real.rpow_nonneg (inv_nonneg.mpr ht.le) _)

lemma relative_budget {n : ℕ} (hn : 0 < n) {q s G μ : ℝ} (hq : 0 < q) (hs : 0 < s)
    (hG : 0 ≤ G) :
    (n : ℝ) * (G / s) ^ q = (G * (n : ℝ) ^ q⁻¹ / s) ^ q ∧
    ((4096 * G ≤ μ * (n : ℝ) ^ (1 - q⁻¹)) →
      4096 * (G * (n : ℝ) ^ q⁻¹ / s) ≤ (n : ℝ) * μ / s) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  constructor
  · rw [Real.div_rpow hG hs.le, Real.div_rpow (mul_nonneg hG (Real.rpow_nonneg hn'.le _)) hs.le,
      Real.mul_rpow hG (Real.rpow_nonneg hn'.le _), Real.rpow_inv_rpow hn'.le hq.ne']
    ring
  · intro h
    rw [Real.rpow_sub hn', Real.rpow_one] at h
    have he := (le_div_iff₀ (Real.rpow_pos_of_pos hn' q⁻¹)).mp
      (show 4096 * G ≤ μ * n / (n : ℝ) ^ q⁻¹ by rwa [mul_div_assoc])
    calc
      _ = (4096 * G * (n : ℝ)^q⁻¹) / s := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (he.trans_eq (mul_comm μ _)) hs.le

end LongTails.Proofs.BatchedOrderMomentScale
