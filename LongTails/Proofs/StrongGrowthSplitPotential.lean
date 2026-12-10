import LongTails.Proofs.SymmetricGeneralizedDescent
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic

open scoped RealInnerProductSpace

namespace LongTails.Proofs.StrongGrowthSplitPotential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma interpolation_gain (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (x y v z u g : E) (A a r c : ℝ)
    (hA : 0 ≤ A) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hcap : a ≤ (A + a) * r) (hy : y = (1 - r) • x + r • v)
    (hs : ∀ w, f y + ⟪g, w - y⟫ ≤ f w)
    (hz : f z ≤ f y - c * a * r * ‖g‖ ^ 2) :
    let t := a / ((A + a) * r)
    (A + a) * (f ((1 - t) • x + t • z) - f u) - A * (f x - f u) ≤
      a * ⟪g, v - u⟫ - c * a ^ 2 * ‖g‖ ^ 2 := by
  let t := a / ((A + a) * r)
  change (A + a) * (f ((1 - t) • x + t • z) - f u) - A * (f x - f u) ≤ _
  have hAa : 0 < A + a := by positivity
  have ht : 0 ≤ t := div_nonneg ha.le (mul_pos hAa hr).le
  have ht1 : t ≤ 1 := (div_le_one (mul_pos hAa hr)).2 hcap
  have hc := hf.2 (Set.mem_univ x) (Set.mem_univ z) (sub_nonneg.mpr ht1) ht
    (by ring : 1 - t + t = 1)
  simp only [smul_eq_mul] at hc
  have hw : 0 ≤ a * (1-r) := mul_nonneg ha.le (sub_nonneg.mpr hr1)
  have he' : r * ⟪g, v-u⟫ = -(1-r) * ⟪g, x-y⟫ - r * ⟪g, u-y⟫ := by
    rw [hy]
    simp only [inner_sub_right, inner_add_right, real_inner_smul_right]
    ring
  have htId : (A+a)*r*t = a := by dsimp [t]; field_simp
  apply le_of_mul_le_mul_left (a := r) _ hr
  nlinarith only [mul_le_mul_of_nonneg_left hc (mul_pos hr hAa).le,
    mul_le_mul_of_nonneg_left hz ha.le,
    mul_le_mul_of_nonneg_left (hs x) hw,
    mul_le_mul_of_nonneg_left (hs u) (mul_pos ha hr).le,
    congrArg (fun k : ℝ => k * f x) htId,
    congrArg (fun k : ℝ => k * f z) htId,
    congrArg (fun k : ℝ => a*k) he']


lemma split_energy_step (f : E → ℝ) (hf : ConvexOn ℝ Set.univ f)
    (x y v z u g m v' : E) (A a r c : ℝ)
    (hA : 0 ≤ A) (ha : 0 < a) (hr : 0 < r) (hr1 : r ≤ 1)
    (hcap : a ≤ (A + a) * r) (hy : y = (1 - r) • x + r • v)
    (hs : ∀ w, f y + ⟪g, w - y⟫ ≤ f w)
    (hz : f z ≤ f y - c * a * r * ‖g‖ ^ 2)
    (hv : ‖v' - u‖ ≤ ‖v - a • m - u‖) :
    let t := a / ((A + a) * r)
    (A + a) * (f ((1 - t) • x + t • z) - f u) + ‖v' - u‖ ^ 2 / 2 ≤
      A * (f x - f u) + ‖v - u‖ ^ 2 / 2 - c * a ^ 2 * ‖g‖ ^ 2 +
        a * ⟪g - m, v - u⟫ + a ^ 2 * ‖m‖ ^ 2 / 2 := by
  have h := interpolation_gain f hf x y v z u g A a r c hA ha hr hr1 hcap hy hs hz
  have hd := pow_le_pow_left₀ (norm_nonneg _) hv 2
  rw [show v - a • m - u = (v-u) - a • m by module, norm_sub_sq_real (v-u) (a • m),
    real_inner_smul_right, real_inner_comm m (v-u), norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hd
  dsimp only at h ⊢
  rw [inner_sub_left]
  linarith

lemma pilot_descent [CompleteSpace E] {f : E → ℝ} {g : E → E}
    (hgrad : ∀ x, HasGradientAt f (g x) x) (hg : Continuous g)
    {L0 L1 : ℝ} (hL0 : 0 < L0) (hL1 : 0 < L1)
    (hgs : ∀ x y, ‖g x - g y‖ ≤
      (L0 + L1 * sSup ((fun z => ‖g z‖) '' segment ℝ x y)) * ‖x - y‖)
    (y p : E) {s : ℝ} (hs : 0 < s)
    (hp : ‖p - g y‖ ≤ ‖g y‖ / 8)
    (hstep : s * (L0 + 2 * L1 * ‖p‖) ≤ 1 / 16) :
    f (y - s • p) ≤ f y - s / 2 * ‖g y‖ ^ 2 := by
  have hn := norm_sub_norm_le p (g y)
  have hn' := norm_sub_norm_le (g y) p
  rw [norm_sub_rev (g y) p] at hn'
  have hp2 : ‖p‖ ^ 2 ≤ 2 * ‖g y‖ ^ 2 := by
    nlinarith [sq_nonneg (‖g y‖), mul_nonneg
      (show 0 ≤ 9 * ‖g y‖ - 8 * ‖p‖ by linarith)
      (show 0 ≤ 9 * ‖g y‖ + 8 * ‖p‖ by positivity)]
  have hi := real_inner_le_norm (g y) (g y - p)
  rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_rev (g y) p] at hi
  have hip : 7 / 8 * ‖g y‖ ^ 2 ≤ ⟪g y, p⟫ := by
    nlinarith [mul_le_mul_of_nonneg_left hp (norm_nonneg (g y))]
  have hsmall : L1 * (s * ‖p‖) ≤ 1 := by
    nlinarith [mul_pos hs hL0, mul_nonneg (mul_nonneg hs.le hL1.le) (norm_nonneg p)]
  have he : Real.exp (L1 * (s * ‖p‖)) ≤ 3 :=
    (Real.exp_le_exp.mpr hsmall).trans Real.exp_one_lt_three.le
  have hcurv : s * (L0 + L1 * ‖g y‖) ≤ 1 / 16 := by
    have hnorm : ‖g y‖ ≤ 2 * ‖p‖ := by linarith [norm_nonneg (g y)]
    nlinarith [mul_le_mul_of_nonneg_left hnorm (mul_nonneg hs.le hL1.le)]
  have hrem : (L0 + L1 * ‖g y‖) * Real.exp (L1 * (s * ‖p‖)) / 2 *
      (s * ‖p‖) ^ 2 ≤ (3/16) * s * ‖g y‖ ^ 2 := by
    calc
      _ = s * ((s * (L0 + L1 * ‖g y‖)) * Real.exp (L1 * (s * ‖p‖)) * ‖p‖ ^ 2) / 2 := by ring
      _ ≤ s * ((1/16 : ℝ) * 3 * (2 * ‖g y‖ ^ 2)) / 2 := by gcongr
      _ = _ := by ring
  have h := SymmetricGeneralizedDescent.objective_upper hgrad hg hL0.le hL1 hgs y (-(s • p))
  rw [← sub_eq_add_neg, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_eq_abs, abs_of_pos hs] at h
  nlinarith only [h, hrem, mul_le_mul_of_nonneg_left hip hs.le,
    mul_nonneg hs.le (sq_nonneg ‖g y‖)]

end LongTails.Proofs.StrongGrowthSplitPotential
