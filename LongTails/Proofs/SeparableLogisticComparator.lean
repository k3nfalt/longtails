import LongTails.Proofs.SeparableLogisticExecution
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticComparator

lemma loss_le_twice_weight {s : ℝ} (h : Real.sigmoid (-s) < 1/2) :
    Real.log (1 + Real.exp (-s)) ≤ 2 * Real.sigmoid (-s) := by
  have hc : 1 ≤ 2 * Real.sigmoid s := by rw [Real.sigmoid_neg] at h; linarith
  rw [← Real.sigmoid_mul_rexp_neg s, ← mul_assoc]
  calc
    _ ≤ Real.exp (-s) := by
      simpa using Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp (-s) by positivity)
    _ ≤ _ := le_mul_of_one_le_left (Real.exp_pos _).le hc

lemma softplus_tangent (s t : ℝ) :
    Real.log (1 + Real.exp (-s)) + (s - t) * Real.sigmoid (-s) ≤
      Real.log (1 + Real.exp (-t)) := by
  let q := Real.sigmoid (-s)
  have hq : 0 ≤ q := Real.sigmoid_nonneg _
  have hq' : 0 ≤ 1 - q := sub_nonneg.mpr (Real.sigmoid_le_one _)
  have h := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (s - t))
    hq' hq (by ring : 1 - q + q = 1)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have hfrac : q * (1 + Real.exp (-s)) = Real.exp (-s) := by
    dsimp [q, Real.sigmoid]
    rw [neg_neg, Real.exp_neg]
    field_simp; ring
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_log (by positivity),
    Real.exp_log (by positivity)]
  rw [mul_comm (s - t), ← show q = Real.sigmoid (-s) from rfl]
  calc
    (1 + Real.exp (-s)) * Real.exp (q * (s - t)) ≤
      (1 + Real.exp (-s)) * (1 - q + q * Real.exp (s - t)) := by gcongr
    _ = 1 + Real.exp (-t) := by
      have he : Real.exp (-s) * Real.exp (s - t) = Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination -hfrac + Real.exp (s - t) * hfrac + he

lemma norm_signed_le {p : Params} (D : Data p) (i : Fin p.n) :
    ‖signed D i‖ ≤ radius D := by
  have h : ‖D.x i‖ ≤ radius D := le_ciSup (Finite.bddAbove_range (fun j => ‖D.x j‖)) i
  unfold signed
  split <;> simpa using h

lemma exists_separator {p : Params} (D : Instance p) (hγ : 0 < p.γ) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, p.γ / 2 ≤ ⟪u, signed D.val i⟫ := by
  let e : Point p := EuclideanSpace.single (0 : Fin p.n) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨e, he⟩⟩
  have hm : p.γ / 2 < margin D.val := by rw [D.property.1]; linarith
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup hm
  refine ⟨u.val, u.property, fun i => hu.le.trans ?_⟩
  exact ciInf_le (Finite.bddBelow_range (fun j => ⟪u.val, signed D.val j⟫)) i

noncomputable def mass {p : Params} (D : Data p) (w : Point p) : ℝ :=
  (∑ i, Real.sigmoid (-⟪w, signed D i⟫)) / (p.n : ℝ)

lemma mass_mem {p : Params} (D : Data p) (w : Point p) :
    0 ≤ mass D w ∧ mass D w ≤ 1 := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun i _ => Real.sigmoid_nonneg _) hn.le
  · rw [mass, div_le_iff₀ hn, one_mul]
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun (i : Fin p.n) _ => Real.sigmoid_le_one (-⟪w, signed D i⟫))

lemma gradient_norm_le {p : Params} (D : Data p) (w : Point p) :
    ‖gradient D w‖ ≤ mass D w * radius D := by
  let q := fun i => Real.sigmoid (-⟪w, signed D i⟫)
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  rw [gradient, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ (p.n : ℝ)⁻¹ * ∑ i, ‖q i • signed D i‖ := by
      exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (p.n : ℝ)⁻¹ * ∑ i, q i * radius D := by
      gcongr with i
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sigmoid_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_signed_le D i) (Real.sigmoid_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; unfold mass q; ring

lemma gradient_sq_le {p : Params} (D : Data p) (w : Point p) :
    ‖gradient D w‖ ^ 2 ≤ radius D ^ 2 * mass D w := by
  have hnorm := gradient_norm_le D w
  have hr := (norm_nonneg _).trans (norm_signed_le D (0 : Fin p.n))
  obtain ⟨hm, hm'⟩ := mass_mem D w
  calc
    _ ≤ (mass D w * radius D) ^ 2 := by gcongr
    _ ≤ radius D ^ 2 * mass D w := by
      rw [mul_pow, mul_comm (radius D ^ 2)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg hm (sub_nonneg.mpr hm')]) (sq_nonneg _)

end LongTails.Proofs.SeparableLogisticComparator
