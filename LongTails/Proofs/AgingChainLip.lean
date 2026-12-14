import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Dual

open scoped RealInnerProductSpace

namespace LongTails.Proofs.AgingChainLip

section normed

variable {E : Type*} [NormedAddCommGroup E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma lip_smul_support (a : E → ℝ) (V : E → F) (S : Set E) (A La B LV : ℝ)
    (hA0 : 0 ≤ A) (hLa0 : 0 ≤ La) (hB0 : 0 ≤ B) (hLV0 : 0 ≤ LV)
    (hA : ∀ x, |a x| ≤ A) (ha0 : ∀ x, x ∉ S → a x = 0)
    (hLa : ∀ x y, |a x - a y| ≤ La * ‖x - y‖) (hB : ∀ x ∈ S, ‖V x‖ ≤ B)
    (hLV : ∀ x ∈ S, ∀ y ∈ S, ‖V x - V y‖ ≤ LV * ‖x - y‖) (x y : E) :
    ‖a x • V x - a y • V y‖ ≤ (A * LV + B * La) * ‖x - y‖ := by
  have hd := norm_nonneg (x - y)
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · have e : a x • V x - a y • V y = a x • (V x - V y) + (a x - a y) • V y := by
      rw [smul_sub, sub_smul]; abel
    rw [e]
    calc ‖a x • (V x - V y) + (a x - a y) • V y‖
        ≤ ‖a x • (V x - V y)‖ + ‖(a x - a y) • V y‖ := norm_add_le _ _
      _ = |a x| * ‖V x - V y‖ + |a x - a y| * ‖V y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ A * (LV * ‖x - y‖) + (La * ‖x - y‖) * B := by
          apply add_le_add
          · exact mul_le_mul (hA x) (hLV x hx y hy) (norm_nonneg _) hA0
          · exact mul_le_mul (hLa x y) (hB y hy) (norm_nonneg _) (by positivity)
      _ = (A * LV + B * La) * ‖x - y‖ := by ring
  · rw [ha0 y hy, zero_smul, sub_zero, norm_smul, Real.norm_eq_abs]
    have h1 : |a x| ≤ La * ‖x - y‖ := by
      have := hLa x y
      rwa [ha0 y hy, sub_zero] at this
    calc |a x| * ‖V x‖ ≤ (La * ‖x - y‖) * B :=
          mul_le_mul h1 (hB x hx) (norm_nonneg _) (by positivity)
      _ ≤ (A * LV + B * La) * ‖x - y‖ := by nlinarith [mul_nonneg hA0 hLV0]
  · rw [ha0 x hx, zero_smul, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs]
    have h1 : |a y| ≤ La * ‖x - y‖ := by
      have := hLa x y
      rwa [ha0 x hx, zero_sub, abs_neg] at this
    calc |a y| * ‖V y‖ ≤ (La * ‖x - y‖) * B :=
          mul_le_mul h1 (hB y hy) (norm_nonneg _) (by positivity)
      _ ≤ (A * LV + B * La) * ‖x - y‖ := by nlinarith [mul_nonneg hA0 hLV0]
  · rw [ha0 x hx, ha0 y hy]
    simp only [zero_smul, sub_self, norm_zero]
    positivity

lemma clip_sq_lipschitz (c : ℝ) (hc : 0 ≤ c) (x y : E) :
    |min (‖x‖ ^ 2) (c ^ 2) - min (‖y‖ ^ 2) (c ^ 2)| ≤ 2 * c * ‖x - y‖ := by
  have hx := norm_nonneg x
  have hy := norm_nonneg y
  have hrev : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
  have h1 := abs_le.mp hrev
  rw [abs_le]
  rcases le_total (‖x‖) c with hxc | hxc <;> rcases le_total (‖y‖) c with hyc | hyc
  · rw [min_eq_left (by nlinarith), min_eq_left (by nlinarith)]
    constructor <;> nlinarith
  · rw [min_eq_left (by nlinarith), min_eq_right (by nlinarith)]
    constructor <;> nlinarith
  · rw [min_eq_right (by nlinarith), min_eq_left (by nlinarith)]
    constructor <;> nlinarith
  · rw [min_eq_right (by nlinarith), min_eq_right (by nlinarith)]
    constructor <;> nlinarith [mul_nonneg hc (norm_nonneg (x - y))]

lemma comp_normSq_lipschitz (g dg : ℝ → ℝ) (c D : ℝ) (hc : 0 ≤ c) (hD : 0 ≤ D)
    (hg : ∀ s, HasDerivAt g (dg s) s) (hdg : ∀ s, |dg s| ≤ D)
    (hconst : ∀ s, c ^ 2 ≤ s → g s = g (c ^ 2)) (x y : E) :
    |g (‖x‖ ^ 2) - g (‖y‖ ^ 2)| ≤ D * (2 * c) * ‖x - y‖ := by
  have hclip : ∀ z : E, g (‖z‖ ^ 2) = g (min (‖z‖ ^ 2) (c ^ 2)) := by
    intro z
    rcases le_total (‖z‖ ^ 2) (c ^ 2) with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hconst _ h]
  rw [hclip x, hclip y]
  have hmv : ∀ s s' : ℝ, |g s - g s'| ≤ D * |s - s'| := by
    intro s s'
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (s := Set.univ)
      (fun x _ => (hg x).hasDerivWithinAt) (fun x _ => by simpa using hdg x) convex_univ
      (Set.mem_univ s') (Set.mem_univ s)
    simpa [Real.norm_eq_abs] using this
  have h2 := clip_sq_lipschitz c hc x y
  calc |g (min (‖x‖ ^ 2) (c ^ 2)) - g (min (‖y‖ ^ 2) (c ^ 2))|
      ≤ D * |min (‖x‖ ^ 2) (c ^ 2) - min (‖y‖ ^ 2) (c ^ 2)| := hmv _ _
    _ ≤ D * (2 * c * ‖x - y‖) := mul_le_mul_of_nonneg_left h2 hD
    _ = D * (2 * c) * ‖x - y‖ := by ring

end normed

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma lipschitz_of_grad_bound [CompleteSpace E] (f : E → ℝ) (g : E → E) (G : ℝ)
    (hf : ∀ x, HasGradientAt f (g x) x) (hG : ∀ x, ‖g x‖ ≤ G) (x y : E) :
    |f x - f y| ≤ G * ‖x - y‖ := by
  have h := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le (s := Set.univ) (f := f)
    (f' := fun x => InnerProductSpace.toDual ℝ E (g x))
    (fun x _ => (hf x).hasFDerivAt.hasFDerivWithinAt)
    (fun x _ => by
      rw [LinearIsometryEquiv.norm_map]; exact hG x)
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  simpa [Real.norm_eq_abs] using h

end LongTails.Proofs.AgingChainLip
