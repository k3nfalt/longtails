import LongTails.Proofs.SeparableLogisticSGDSlowDrift
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSGDLastIterate

lemma softplus_tangent' (s t : ℝ) :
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

lemma sigmoid_sq_le_softplus (m : ℝ) :
    Real.sigmoid (-m) ^ 2 ≤ Real.log (1 + Real.exp (-m)) := by
  have hq0 : 0 ≤ Real.sigmoid (-m) := Real.sigmoid_nonneg _
  have hq1 : Real.sigmoid (-m) ≤ 1 := Real.sigmoid_le_one _
  have hpos : 0 < 1 + Real.exp (-m) := by positivity
  have h1 : 1 - Real.sigmoid (-m) = (1 + Real.exp (-m))⁻¹ := by
    rw [← Real.sigmoid_neg, neg_neg, Real.sigmoid_def]
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.2 hpos)
  rw [Real.log_inv, ← h1] at h2
  nlinarith

variable {d : ℕ}

lemma step_inequality (w v z : EuclideanSpace ℝ (Fin d)) {η R : ℝ} (hη : 0 ≤ η)
    (hz : ‖z‖ ≤ R) :
    ‖w + (η * Real.sigmoid (-⟪w, z⟫)) • z - v‖ ^ 2 ≤
      ‖w - v‖ ^ 2 - 2 * η * (Real.log (1 + Real.exp (-⟪w, z⟫)) - Real.log (1 + Real.exp (-⟪v, z⟫)))
        + η ^ 2 * R ^ 2 * Real.log (1 + Real.exp (-⟪w, z⟫)) := by
  set s := Real.sigmoid (-⟪w, z⟫)
  have hs0 : 0 ≤ s := Real.sigmoid_nonneg _
  have hexp : ‖w + (η * s) • z - v‖ ^ 2 =
      ‖w - v‖ ^ 2 + 2 * (η * s) * (⟪w, z⟫ - ⟪v, z⟫) + (η * s) ^ 2 * ‖z‖ ^ 2 := by
    have : w + (η * s) • z - v = (w - v) + (η * s) • z := by abel
    rw [this, norm_add_sq_real, norm_smul, Real.norm_eq_abs, real_inner_smul_right,
      inner_sub_left, mul_pow, sq_abs]
    ring
  have htan := softplus_tangent' ⟪w, z⟫ ⟪v, z⟫
  have hsq := sigmoid_sq_le_softplus ⟪w, z⟫
  have hz2 : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hl0 : 0 ≤ Real.log (1 + Real.exp (-⟪w, z⟫)) := le_trans (sq_nonneg _) hsq
  rw [hexp]
  have h1 : 2 * (η * s) * (⟪w, z⟫ - ⟪v, z⟫) ≤
      -(2 * η * (Real.log (1 + Real.exp (-⟪w, z⟫)) - Real.log (1 + Real.exp (-⟪v, z⟫)))) := by
    nlinarith
  have h2 : (η * s) ^ 2 * ‖z‖ ^ 2 ≤ η ^ 2 * R ^ 2 * Real.log (1 + Real.exp (-⟪w, z⟫)) := by
    have ha : (η * s) ^ 2 * ‖z‖ ^ 2 ≤ (η * s) ^ 2 * R ^ 2 :=
      mul_le_mul_of_nonneg_left hz2 (sq_nonneg _)
    have hb : (η * s) ^ 2 * R ^ 2 = η ^ 2 * R ^ 2 * s ^ 2 := by ring
    have hc : η ^ 2 * R ^ 2 * s ^ 2 ≤ η ^ 2 * R ^ 2 * Real.log (1 + Real.exp (-⟪w, z⟫)) :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    linarith
  linarith

noncomputable def harm : ℕ → ℝ
  | 0 => 0
  | k + 1 => harm k + 1 / ((k : ℝ) + 1)

lemma harm_le (k : ℕ) (hk : 1 ≤ k) : harm k ≤ 1 + Real.log k := by
  induction k, hk using Nat.le_induction with
  | base => simp [harm]
  | succ k hk ih =>
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k / (k + 1) by positivity)
    rw [Real.log_div hk0.ne' (by positivity)] at h
    have hfrac : (k : ℝ) / (k + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by field_simp; ring
    simp only [harm]
    push_cast
    linarith

lemma last_le_average (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t) {c : ℝ} (T : ℕ)
    (h : ∀ k < T, (1 - c) * ∑ t ∈ Finset.Icc (T - (k + 1)) T, a t ≤
      ((k : ℝ) + 2) * a (T - (k + 1)))
    (k : ℕ) (hk : k ≤ T) :
    a T ≤ Real.exp (c * harm k) * (∑ t ∈ Finset.Icc (T - k) T, a t) / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp [harm]
  | succ k ih =>
    have hkT : k < T := hk
    have ih' := ih hkT.le
    have hstep := h k hkT
    have hsplit : ∑ t ∈ Finset.Icc (T - (k + 1)) T, a t =
        a (T - (k + 1)) + ∑ t ∈ Finset.Icc (T - k) T, a t := by
      have : Finset.Icc (T - (k + 1)) T = insert (T - (k + 1)) (Finset.Icc (T - k) T) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [this, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    set A1 := ∑ t ∈ Finset.Icc (T - (k + 1)) T, a t
    set A0 := ∑ t ∈ Finset.Icc (T - k) T, a t
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hA0 : A0 * ((k : ℝ) + 2) ≤ A1 * ((k : ℝ) + 1 + c) := by nlinarith
    have hexp : Real.exp (c * harm (k + 1)) =
        Real.exp (c * harm k) * Real.exp (c / ((k : ℝ) + 1)) := by
      rw [← Real.exp_add]; congr 1; simp only [harm]; ring
    have he1 : 1 + c / ((k : ℝ) + 1) ≤ Real.exp (c / ((k : ℝ) + 1)) := by
      linarith [Real.add_one_le_exp (c / ((k : ℝ) + 1))]
    have hE : 0 < Real.exp (c * harm k) := Real.exp_pos _
    have hfrac : A0 / ((k : ℝ) + 1) ≤ (1 + c / ((k : ℝ) + 1)) * (A1 / ((k : ℝ) + 2)) := by
      rw [div_le_iff₀ hk1]
      have : (1 + c / ((k : ℝ) + 1)) * (A1 / ((k : ℝ) + 2)) * ((k : ℝ) + 1) =
          A1 * ((k : ℝ) + 1 + c) / ((k : ℝ) + 2) := by field_simp
      rw [this, le_div_iff₀ hk2]
      exact hA0
    have hA1 : 0 ≤ A1 / ((k : ℝ) + 2) :=
      div_nonneg (Finset.sum_nonneg fun t _ => ha t) hk2.le
    calc a T ≤ Real.exp (c * harm k) * A0 / ((k : ℝ) + 1) := ih'
      _ = Real.exp (c * harm k) * (A0 / ((k : ℝ) + 1)) := by ring
      _ ≤ Real.exp (c * harm k) * ((1 + c / ((k : ℝ) + 1)) * (A1 / ((k : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_left hfrac hE.le
      _ ≤ Real.exp (c * harm (k + 1)) * A1 / (((k + 1 : ℕ) : ℝ) + 1) := by
          rw [hexp]
          push_cast
          have hmono := mul_le_mul_of_nonneg_right he1 hA1
          have hEm := mul_le_mul_of_nonneg_left hmono hE.le
          calc Real.exp (c * harm k) * ((1 + c / ((k : ℝ) + 1)) * (A1 / ((k : ℝ) + 2)))
              ≤ Real.exp (c * harm k) * (Real.exp (c / ((k : ℝ) + 1)) * (A1 / ((k : ℝ) + 2))) :=
                hEm
            _ = Real.exp (c * harm k) * Real.exp (c / ((k : ℝ) + 1)) * A1 / ((k : ℝ) + 1 + 1) := by
                rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; ring

end LongTails.Proofs.SeparableLogisticSGDLastIterate
