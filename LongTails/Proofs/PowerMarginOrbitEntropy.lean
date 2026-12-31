import LongTails.Proofs.PowerMarginOrbitStart
import LongTails.Proofs.PowerMarginOrbitPairs
import LongTails.Proofs.PowerMarginErosionSlice

open Finset Real
open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginOrbit
open OracleTemplate.NonconvexFiniteSum

variable {k d : ℕ}

noncomputable def spread (x : ℝ) := (1-exp (-x^2))/2

lemma spread_bounds (x : ℝ) : spread x ∈ Set.Icc (0:ℝ) 1 := by
  have h := exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))
  unfold spread
  constructor <;> linarith [exp_pos (-x^2)]

lemma charge (B : Fin k → Fin d → ℝ) {f : (Fin k → Bits d) → ℝ}
    (hf : Fund (allowance B) Set.univ f) :
    (𝔼 x, f x) ≤ -∑ i, ∑ j, spread (B i j) := by
  apply hf.below
  unfold allowance
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp_rw [←sum_neg_distrib,exp_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => prod_nonneg fun _ _ => by positivity)
  intro i _
  apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
  intro j _
  refine le_trans ?_ (add_one_le_exp _)
  unfold spread
  linarith

open MeasureTheory ProbabilityTheory

lemma spread_cost :
    1/32 ≤ (∫ x, spread x ∂gaussianReal 0 1) := by
  let T := {x : ℝ | (1:ℝ)/2 ≤ |0+x|}
  have ht : MeasurableSet T := measurableSet_le measurable_const (by fun_prop)
  have hm : 1/2 ≤ (gaussianReal 0 1).real T := by
    have h := GaussianFacts.large_prob 1 one_ne_zero 0 (1/2) (by norm_num)
    norm_num at h
    unfold T
    norm_num
    linarith
  have hi : Integrable spread (gaussianReal 0 1) := by
    refine Integrable.of_bound (by unfold spread; fun_prop) 1 (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (spread_bounds x).1]
    exact (spread_bounds x).2
  have he : Integrable (T.indicator fun _ => (1:ℝ)/16) (gaussianReal 0 1) :=
    (integrable_const _).indicator ht
  refine le_trans ?_ (integral_mono he hi ?_)
  · rw [integral_indicator ht,setIntegral_const,smul_eq_mul]
    linarith
  intro x
  by_cases hx : x ∈ T
  · rw [Set.indicator_of_mem hx,spread,exp_neg,inv_eq_one_div]
    have hl : 1/2 ≤ |x| := by simpa [T] using hx
    have hv : 5/4 ≤ exp (x^2) := by nlinarith [sq_abs x,add_one_le_exp (x^2)]
    linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 5/4) hv]
  rw [Set.indicator_of_notMem hx]
  exact (spread_bounds x).1

end LongTails.Proofs.PowerMarginOrbit
