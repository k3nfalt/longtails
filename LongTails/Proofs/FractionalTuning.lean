import LongTails.Setups.RelativeMonotoneEquations
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

open LongTails.Setups.RelativeMonotoneEquations
open scoped Real

namespace LongTails.Proofs.Fractional

structure Tuning (P : Params) (p b η : ℝ) (n : ℕ) : Prop where
  positive : 0 < p
  below : p < 1
  margin : 0 < b
  step : 0 < η
  step_eq : P.L * η = b / 2
  angle : P.α + b ≤ Real.cos (p * (π / 2))
  cap : P.α + b / 2 ≤ 1
  calls : 0 < n
  accuracy : 64 * P.L * P.R ≤ P.ε * b ^ 2 * (n : ℝ) ^ p

lemma tune {P : Params} (hv : spec.valid P) (h : P.ε < P.L * P.R) :
    let T := 64 * P.L * P.R / ((1 - P.α) ^ 2 * P.ε)
    let s := 1 + Real.log T
    let p := (1 - 1 / s) / P.γ
    let b := (1 - P.α) / s
    Tuning P p b (b / (2 * P.L)) ⌈(T * s ^ 2) ^ (1 / p)⌉₊ := by
  obtain ⟨hl, hr, ha, hu, he, hγ⟩ := hv
  let T := 64 * P.L * P.R / ((1 - P.α) ^ 2 * P.ε)
  let s := 1 + Real.log T
  let p := (1 - 1 / s) / P.γ
  let b := (1 - P.α) / s
  have ht : 1 < T := by
    have hh : (1 - P.α) ^ 2 ≤ 1 := by nlinarith
    unfold T
    rw [one_lt_div (by have := sub_pos.mpr hu; positivity)]
    linarith [mul_le_mul_of_nonneg_right hh he.le]
  have ht0 : 0 < T := by linarith
  have hs : 1 < s := by unfold s; linarith [Real.log_pos ht]
  have hs0 : 0 < s := by linarith
  have hq : 0 < 1 / s := by positivity
  have hq' : 1 / s < 1 := (div_lt_one hs0).mpr hs
  have hθ := Real.arccos_pos.mpr hu
  have hθ' := Real.arccos_le_pi_div_two.mpr ha
  have heq : p = 2 * Real.arccos P.α / π * (1 - 1 / s) := by
    unfold p
    rw [hγ, div_div_eq_mul_div]
    ring
  have hp : 0 < p := by rw [heq]; exact mul_pos (by positivity) (by linarith)
  have hp' : p < 1 := by
    rw [heq]
    have h1 : 2 * Real.arccos P.α / π ≤ 1 :=
      (div_le_one Real.pi_pos).mpr (by linarith)
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by linarith : 0 ≤ 1 - 1 / s) h1)
      (by linarith)
  have hb : 0 < b := div_pos (sub_pos.mpr hu) hs0
  have hn := Real.rpow_pos_of_pos (show 0 < T * s ^ 2 by positivity) (1 / p)
  refine ⟨hp, hp', hb, div_pos hb (by positivity), ?_, ?_, ?_, Nat.ceil_pos.mpr hn, ?_⟩
  · change P.L * (b / (2 * P.L)) = b / 2
    field_simp
  · have hc := strictConcaveOn_cos_Icc.concaveOn.2
      (show Real.arccos P.α ∈ Set.Icc (-(π / 2)) (π / 2) from ⟨by linarith, hθ'⟩)
      (show (0 : ℝ) ∈ Set.Icc (-(π / 2)) (π / 2) from
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
      (show 0 ≤ 1 - 1 / s by linarith) hq.le (by ring)
    rw [smul_zero, add_zero, Real.cos_zero, Real.cos_arccos (by linarith) hu.le] at hc
    simp only [smul_eq_mul] at hc
    change P.α + b ≤ Real.cos (p * (π / 2))
    rw [show p * (π / 2) = (1 - 1 / s) * Real.arccos P.α by
      rw [heq]; field_simp]
    convert hc using 1
    unfold b
    ring
  · change P.α + b / 2 ≤ 1
    have hh : b ≤ 1 - P.α := div_le_self (by linarith) hs.le
    linarith
  · have hx := Real.rpow_le_rpow hn.le (Nat.le_ceil _) hp.le
    rw [one_div, Real.rpow_inv_rpow (by positivity) hp.ne'] at hx
    rw [← one_div p] at hx
    change 64 * P.L * P.R ≤ P.ε * b ^ 2 * _
    apply le_trans _ (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ P.ε * b ^ 2))
    have hu' := sub_pos.mpr hu
    unfold b T
    exact le_of_eq (by field_simp)

end LongTails.Proofs.Fractional
