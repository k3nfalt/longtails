import LongTails.Algorithms.GradedEnvelope
import Mathlib.Tactic

open scoped RealInnerProductSpace

namespace LongTails.Proofs.GradedEnvelope

open LongTails.Algorithms.GradedEnvelope

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma blend_sq (θ : ℝ) (x z u : E) :
    ‖blend θ x z - u‖ ^ 2 = (1 - θ) * ‖x - u‖ ^ 2 + θ * ‖z - u‖ ^ 2 -
      θ * (1 - θ) * ‖x - z‖ ^ 2 := by
  have he : blend θ x z - u = (1 - θ) • (x - u) + θ • (z - u) := by
    unfold blend
    module
  have hd : x - z = (x - u) - (z - u) := by abel
  rw [he, hd, norm_add_sq_real, norm_sub_sq_real (x - u) (z - u), norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  ring

lemma momentum_identity {θ : ℝ} {w v w' u G : E} (hw : w' = blend θ w v) :
    ‖w' - u‖ ^ 2 - 2 * θ * ⟪G, w' - u⟫ =
      (1 - θ) * ‖w - u‖ ^ 2 + θ * ‖v - u - G‖ ^ 2 -
      θ * ‖v - w' - G‖ ^ 2 - (1 - θ) * ‖w' - w‖ ^ 2 := by
  have hd : w' - w = -θ • (w - v) := by rw [hw]; unfold blend; module
  have hv : v - w' = (1 - θ) • (v - w) := by rw [hw]; unfold blend; module
  have hinner : ⟪v - u, G⟫ - ⟪v - w', G⟫ = ⟪G, w' - u⟫ := by
    rw [← inner_sub_left, sub_sub_sub_cancel_left, real_inner_comm]
  rw [norm_sub_sq_real (v - u) G, norm_sub_sq_real (v - w') G, hd,
    show ‖v - w'‖ ^ 2 = (1 - θ) ^ 2 * ‖w - v‖ ^ 2 by
      rw [hv, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, norm_sub_rev v w],
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, neg_sq, ← hinner,
    show ‖w' - u‖ ^ 2 = _ from (congrArg (fun z => ‖z - u‖ ^ 2) hw).trans (blend_sq θ w v u)]
  ring

lemma gradient_control {θ : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1) {w v w' G : E}
    (hw : w' = blend θ w v) :
    θ ^ 2 * ‖G‖ ^ 2 ≤ 2 * (θ ^ 2 * ‖v - w' - G‖ ^ 2 + (1 - θ) * ‖w' - w‖ ^ 2) := by
  have he : θ • G = (1 - θ) • (w' - w) - θ • (v - w' - G) := by
    rw [hw]
    unfold blend
    module
  have h := norm_sub_le ((1 - θ) • (w' - w)) (θ • (v - w' - G))
  rw [← he, norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hθ, abs_of_nonneg (sub_nonneg.mpr ht)] at h
  have hs := pow_le_pow_left₀ (by positivity) h 2
  have hl := mul_nonneg (mul_nonneg hθ.le (sub_nonneg.mpr ht)) (sq_nonneg ‖w' - w‖)
  nlinarith only [hs, hl, sq_nonneg ((1 - θ) * ‖w' - w‖ - θ * ‖v - w' - G‖)]

lemma noise_control {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (hd : δ ≤ 1)
    {u G v : E} (herr : ‖v - u - G‖ ^ 2 ≤ a * (1 + δ) * ‖u + G‖ ^ 2) :
    ‖v - u - G‖ ^ 2 - 2 * a * ⟪G, u⟫ ≤ a * (1 + 2 * δ) * ‖u‖ ^ 2 +
      3 * a * ‖G‖ ^ 2 := by
  have hy : 2 * ⟪G, u⟫ ≤ ‖G‖ ^ 2 + ‖u‖ ^ 2 := by
    have := sq_nonneg ‖G - u‖
    rw [norm_sub_sq_real] at this
    linarith
  rw [norm_add_sq_real, real_inner_comm G u] at herr
  linarith only [herr, mul_le_mul_of_nonneg_left hy (show 0 ≤ a * δ by positivity),
    mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hd)) (sq_nonneg ‖G‖)]

lemma dissipation {θ a Q X Y Z : ℝ} (hθ : 0 < θ) (ht : θ ≤ 1 / 2)
    (ha : 16 * a ≤ θ) (hQ : Q * θ ^ 2 ≤ 9 / 32)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hg : θ ^ 2 * X ≤ 2 * (θ ^ 2 * Y + (1 - θ) * Z)) :
    θ * (3 * a * X) ≤ θ * Y + (1 - θ - Q * θ ^ 2) * Z := by
  linarith only [hg, mul_le_mul_of_nonneg_right ha (mul_nonneg hθ.le hX),
    mul_le_mul_of_nonneg_right ht (mul_nonneg hθ.le hY),
    mul_le_mul_of_nonneg_right hQ hZ, mul_le_mul_of_nonneg_right ht hZ,
    mul_nonneg hθ.le hY, hZ]

end LongTails.Proofs.GradedEnvelope
