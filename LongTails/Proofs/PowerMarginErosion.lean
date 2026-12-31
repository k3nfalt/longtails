import LongTails.Proofs.PowerMarginMatrix
import Mathlib.Analysis.MeanInequalities

open Real MeasureTheory ProbabilityTheory Finset

namespace LongTails.Proofs.PowerMarginErosion

variable {u x y t : ℝ}

lemma share (hu : u ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 < y) (ht : 0 ≤ t) :
    t ^ u * x ^ (1-u) ≤ (u*t+(1-u)*(x/y))*y^(1-u) := by
  have h := Real.geom_mean_le_arith_mean2_weighted hu.1 (sub_nonneg.mpr hu.2)
    ht (div_nonneg hx hy.le) (by ring)
  rw [Real.div_rpow hx hy.le, ←mul_div_assoc] at h
  exact (div_le_iff₀ (by positivity)).mp h

lemma share_one (hu : u ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (hy : 0 < y) :
    x ^ (1-u) ≤ (u+(1-u)*(x/y))*y^(1-u) := by
  simpa using share hu hx hy (zero_le_one' ℝ)

lemma spare (hu : u ∈ Set.Icc (0:ℝ) 1) :
    exp (u/64)*(1-u/8) ≤ 1-u/100 := by
  rw [← le_div_iff₀' (exp_pos _), div_eq_mul_inv _ (exp _), ←exp_neg]
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(u/64)))
    (show 0 ≤ 1-u/100 by linarith [hu.2])
  nlinarith only [h,hu.1,sq_nonneg u]

lemma fund {p : ℝ} (hp : p ∈ Set.Icc (0:ℝ) (1/16)) :
    exp (3*p) ≤ 1+(exp (1000*p)-1)/100 := by
  have h : exp (3*p) ≤ 2 := by
    rw [← inv_inv (exp (3*p)), ← exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith [hp.2, Real.add_one_le_exp (-(3*p))])
  have h' := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-(3*p))) (exp_pos (3*p)).le
  rw [←exp_add,add_neg_cancel,exp_zero] at h'
  nlinarith only [h,h',hp.1,Real.add_one_le_exp (1000*p)]

lemma share_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g w : Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hf : Integrable f μ) (hg : Integrable g μ) (hw : Integrable w μ)
    (hy : 0 < ∫ a, f a ∂μ)
    (h : ∀ a, g a ≤ C * (w a ^ u * f a ^ (1-u)))
    (hw' : ∀ a, 0 ≤ w a) (hf' : ∀ a, 0 ≤ f a) :
    (∫ a, g a ∂μ) ≤ C*(u*(∫ a, w a ∂μ)+(1-u))*(∫ a, f a ∂μ)^(1-u) := by
  let z := ∫ a, f a ∂μ
  have ha := (hw.const_mul u).add ((hf.div_const z).const_mul (1-u))
  have hh := integral_mono hg ((ha.mul_const (z^(1-u))).const_mul C)
    (fun a => (h a).trans (mul_le_mul_of_nonneg_left (share hu (hf' a) hy (hw' a)) hC))
  simp only [Pi.add_apply] at hh
  rw [integral_const_mul, integral_mul_const, integral_add (hw.const_mul u)
    ((hf.div_const z).const_mul (1-u)), integral_const_mul, integral_const_mul,
    integral_div, show (∫ a, f a ∂μ) / z = 1 from div_self hy.ne', mul_one, ←mul_assoc] at hh
  exact hh

end LongTails.Proofs.PowerMarginErosion
