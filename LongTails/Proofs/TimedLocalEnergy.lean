import LongTails.Proofs.GdConvex
import LongTails.Proofs.Clipping

open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedLocal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma momentum_identity (u v y r g : E) (a l : ℝ)
    (hy : ⟪y - u + l • (y - v) + a • g, y - r⟫ ≤ 0) :
    2 * a * ⟪g, y - r⟫ + (1 + l) * ‖y - r‖ ^ 2 +
      ‖y - u‖ ^ 2 + l * ‖y - v‖ ^ 2 ≤
      ‖u - r‖ ^ 2 + l * ‖v - r‖ ^ 2 := by
  have he := hy
  simp only [inner_add_left, real_inner_smul_left] at he
  have hp (p : E) :
      2 * ⟪y - p, y - r⟫ = ‖y - p‖ ^ 2 + ‖y - r‖ ^ 2 - ‖p - r‖ ^ 2 := by
    have h := norm_sub_sq_real (y - p) (y - r)
    rw [show y - p - (y - r) = r - p by abel, norm_sub_rev r p] at h
    linarith
  linear_combination 2 * he - hp u - l * hp v

lemma pay_errors (u v y r e b : E) (A l : ℝ) (hl : 0 ≤ l) :
    -2 * (l*A) * ⟪e + b, y - r⟫ ≤
      ‖y - u‖ ^ 2 / 4 + l * ‖y - v‖ ^ 2 / 4 +
      4 * (l*A)^2 * ‖e‖ ^ 2 + 4 * l * A^2 * ‖b‖ ^ 2 -
      2 * (l*A) * (⟪e, u - r⟫ + ⟪b, v - r⟫) := by
  have he := sq_nonneg ‖(4*l*A) • e + (y - u)‖
  have hb := mul_nonneg hl (sq_nonneg ‖(4*A) • b + (y - v)‖)
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, inner_sub_right, inner_add_left] at he hb ⊢
  linarith only [he, hb]

variable [CompleteSpace E]

lemma accelerated_model {f : E → ℝ} {L B c a T : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hB : 0 ≤ B) (hc0 : 0 ≤ c) (ha0 : 0 ≤ a) (hT : 0 < T) (ht : T = B + c + a) (ha : 4 * L * a^2 ≤ T)
    (w z u y r x w' : E)
    (hx : T • x = B • w + c • z + a • u)
    (hw : T • w' = B • w + c • z + a • y) :
    2*T*(f w' - f r) ≤ 2*B*(f w - f r) + 2*c*(f z - f r) +
      2*a*⟪gradient f x, y - r⟫ + ‖y - u‖^2 / 4 := by
  have h := OracleTemplate.Gradient.smooth_upper_bound hg hlip x w'
  have hs := OracleTemplate.Gradient.convex_support hc hg x w
  have hn : T • (w' - x) = a • (y - u) := by rw [smul_sub, hw, hx]; module
  have hd : T * L * ‖w' - x‖^2 ≤ ‖y - u‖^2 / 4 := by
    have he := congrArg (fun q => ‖q‖ ^ 2) hn
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at he
    apply le_of_mul_le_mul_left _ hT
    linarith only [congrArg (fun t => L * t) he,
      mul_le_mul_of_nonneg_right ha (sq_nonneg ‖y - u‖)]
  have hvec : T • (w' - x) = B • (w - x) + c • (z - x) +
      a • (r - x) + a • (y - r) := by
    rw [smul_sub, hw, ht]
    module
  have hi := congrArg (fun q => ⟪gradient f x, q⟫) hvec
  simp only [inner_smul_right, inner_add_right] at hi
  have hz := OracleTemplate.Gradient.convex_support hc hg x z
  have hr := OracleTemplate.Gradient.convex_support hc hg x r
  linarith only [hd, hi, mul_le_mul_of_nonneg_left hz hc0, mul_le_mul_of_nonneg_left hr ha0, mul_le_mul_of_nonneg_left h hT.le,
    mul_le_mul_of_nonneg_left hs hB, congrArg (fun t => t * (f x - f r)) ht]

omit [CompleteSpace E] in
lemma projection (u v r g : E) {D l : ℝ} (a : ℝ) (hl : 0 ≤ l) (hr : ‖r‖ ≤ D) :
    let y := OracleTemplate.clip D ((1+l)⁻¹ • (u + l • v - a • g))
    ⟪y - u + l • (y - v) + a • g, y - r⟫ ≤ 0 := by
  let w := (1+l)⁻¹ • (u + l • v - a • g)
  let y := OracleTemplate.clip D w
  have hp : 0 < 1+l := by positivity
  have he : (1+l) • w = u + l • v - a • g := smul_inv_smul₀ hp.ne' _
  have hi := OracleTemplate.inner_clip_residual_nonpos ((norm_nonneg _).trans hr) hr w
  have h : y - u + l • (y - v) + a • g = (1+l) • (y - w) := by
    rw [smul_sub (1+l), he]
    module
  change ⟪y - u + l • (y - v) + a • g, y - r⟫ ≤ 0
  rw [h, real_inner_smul_left, ← neg_sub w y, ← neg_sub r y, inner_neg_left,
    inner_neg_right, neg_neg]
  exact mul_nonpos_of_nonneg_of_nonpos hp.le hi

lemma energy {f : E → ℝ} {L B c A T l D : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hB : 0 ≤ B) (hl : 0 ≤ l) (hA : 0 ≤ A) (hc0 : 0 ≤ c)
    (hT : 0 < T) (ht : T = B + c + l*A)
    (ha : 4 * L * (l*A)^2 ≤ T) (w z u y r x w' v e b d : E)
    (hx : T • x = B • w + c • z + (l*A) • u)
    (hw : T • w' = B • w + c • z + (l*A) • y)
    (hr : ‖r‖ ≤ D)
    (hy : y = OracleTemplate.clip D ((1+l)⁻¹ •
      (u + l • v - (l*A) • (gradient f x + (e + b) + d)))) :
    2*T*(f w' - f r) + (1+l)*‖y - r‖^2 +
      ‖y - u‖^2 / 2 + 3*l*‖y - v‖^2 / 4 ≤
      2*B*(f w - f r) + ‖u - r‖^2 + 2*c*(f z - f r) + l*‖v - r‖^2 +
      4*(l*A)^2*‖e‖^2 + 4*l*A^2*‖b‖^2 + 4*l*A*D*‖d‖ -
      2*(l*A)*(⟪e, u - r⟫ + ⟪b, v - r⟫) := by
  have hp := projection u v r (gradient f x + (e + b) + d) (l*A) hl hr
  dsimp only at hp
  rw [← hy] at hp
  have h := momentum_identity _ _ _ r _ _ _ hp
  rw [inner_add_left, inner_add_left] at h
  have hyr : ‖y - r‖ ≤ 2 * D := by
    refine (norm_sub_le y r).trans ?_
    rw [hy]
    linarith only [hr, OracleTemplate.norm_clip_le ((norm_nonneg _).trans hr)
      ((1+l)⁻¹ • (u + l • v - (l*A) • (gradient f x + (e + b) + d)))]
  have hd : -⟪d, y - r⟫ ≤ ‖d‖ * (2*D) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm d _).trans
      (mul_le_mul_of_nonneg_left hyr (norm_nonneg _)))
  linarith only [h, accelerated_model hc hg hlip hB hc0 (mul_nonneg hl hA)
    hT ht ha w z u y r x w' hx hw, pay_errors u v y r e b A l hl,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hl hA)]

end LongTails.Proofs.TimedLocal
