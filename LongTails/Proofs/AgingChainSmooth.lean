import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Basic

open scoped RealInnerProductSpace

namespace LongTails.Proofs.AgingChainSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma second_order (φ dφ ddφ : ℝ → ℝ) (B : ℝ) (h1 : ∀ t, HasDerivAt φ (dφ t) t)
    (h2 : ∀ t, HasDerivAt dφ (ddφ t) t) (hB : ∀ t, |ddφ t| ≤ B) :
    |φ 1 - φ 0 - dφ 0| ≤ B := by
  have hd : ∀ t : ℝ, ‖dφ t - dφ 0‖ ≤ B * ‖t - 0‖ := by
    intro t
    exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
      (fun x _ => (h2 x).hasDerivWithinAt) (fun x _ => by simpa using hB x) convex_univ
      (Set.mem_univ 0) (Set.mem_univ t)
  have hχ : ∀ t : ℝ, HasDerivAt (fun s => φ s - dφ 0 * s) (dφ t - dφ 0) t := by
    intro t
    have h := (h1 t).fun_sub ((hasDerivAt_id' t).const_mul (dφ 0))
    simp only [mul_one] at h
    exact h
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖dφ t - dφ 0‖ ≤ B := by
    intro t ht
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    refine (hd t).trans ?_
    rw [sub_zero, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2]
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.Icc (0 : ℝ) 1)
    (fun x _ => (hχ x).hasDerivWithinAt) hbound (convex_Icc 0 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simp only [mul_one, mul_zero, sub_zero, Real.norm_eq_abs, abs_one] at h
  have e : φ 1 - dφ 0 - φ 0 = φ 1 - φ 0 - dφ 0 := by ring
  rw [e] at h
  linarith

lemma lipschitz_of_quadratic (f : E → ℝ) (g : E → E) (C : ℝ)
    (h : ∀ x v, |f (x + v) - f x - ⟪g x, v⟫| ≤ C * ‖v‖ ^ 2) (x y : E) :
    ‖g x - g y‖ ≤ 6 * C * ‖x - y‖ := by
  rcases eq_or_ne x y with hxy | hxy
  · rw [hxy, sub_self, sub_self, norm_zero, mul_zero]
  have hxy' : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hC : 0 ≤ C := by
    have h0 := (abs_nonneg _).trans (h y (x - y))
    by_contra hc
    push Not at hc
    nlinarith [sq_pos_of_pos hxy']
  set d := g x - g y with hd
  set r := ‖x - y‖ with hr
  have hr0 : 0 ≤ r := norm_nonneg _
  rcases eq_or_ne d 0 with hd0 | hd0
  · rw [hd0, norm_zero]; positivity
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
  set w := (r / ‖d‖) • d with hw
  have hwn : ‖w‖ = r := by
    rw [hw, norm_smul, Real.norm_of_nonneg (div_nonneg hr0 hdn.le)]
    field_simp
  have h1 := h y w
  have h2 := h x (y + w - x)
  have h3 := h x (y - x)
  have e2 : x + (y + w - x) = y + w := by abel
  have e3 : x + (y - x) = y := by abel
  rw [e2] at h2
  rw [e3] at h3
  have hn2 : ‖y + w - x‖ ≤ 2 * r := by
    have : y + w - x = w - (x - y) := by abel
    rw [this]
    calc ‖w - (x - y)‖ ≤ ‖w‖ + ‖x - y‖ := norm_sub_le _ _
      _ = 2 * r := by rw [hwn]; ring
  have hn2' : ‖y + w - x‖ ^ 2 ≤ 4 * r ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hn2 2
    nlinarith
  have hn3 : ‖y - x‖ = r := by rw [hr, norm_sub_rev]
  rw [hwn] at h1
  rw [hn3] at h3
  have i1 := (abs_le.mp h1).2
  have i2 := (abs_le.mp h2).1
  have i3 := (abs_le.mp h3).2
  have e4 : ⟪g x, y + w - x⟫ = ⟪g x, w⟫ + ⟪g x, y - x⟫ := by
    rw [← inner_add_right]; congr 1; abel
  rw [e4] at i2
  have hkey : ⟪d, w⟫ ≤ 6 * C * r ^ 2 := by
    rw [hd, inner_sub_left]
    nlinarith [mul_le_mul_of_nonneg_left hn2' hC]
  have e5 : ⟪d, w⟫ = r * ‖d‖ := by
    rw [hw, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  rw [e5] at hkey
  have : r * ‖d‖ ≤ r * (6 * C * r) := by nlinarith
  exact le_of_mul_le_mul_left this hxy'

end LongTails.Proofs.AgingChainSmooth
