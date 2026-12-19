import LongTails.Proofs.GdConvex

open scoped RealInnerProductSpace

namespace LongTails.Proofs.LocalAcceleration

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma momentum_identity (u v y r g : E) (a l : ℝ)
    (hy : y - u + l • (y - v) = -(a • g)) :
    2 * a * ⟪g, y - r⟫ + (1 + l) * ‖y - r‖ ^ 2 +
      ‖y - u‖ ^ 2 + l * ‖y - v‖ ^ 2 =
      ‖u - r‖ ^ 2 + l * ‖v - r‖ ^ 2 := by
  have he := congrArg (fun z => ⟪z, y - r⟫) hy
  simp only [inner_add_left, real_inner_smul_left, inner_neg_left] at he
  have hp (p : E) :
      2 * ⟪y - p, y - r⟫ = ‖y - p‖ ^ 2 + ‖y - r‖ ^ 2 - ‖p - r‖ ^ 2 := by
    have h := norm_sub_sq_real (y - p) (y - r)
    rw [show y - p - (y - r) = r - p by abel, norm_sub_rev r p] at h
    linarith
  linear_combination 2 * he - hp u - l * hp v

lemma pay_errors (u v y r e b : E) (A l : ℝ) (hl : 0 ≤ l) :
    -2 * (l*A) * ⟪e + b, y - r⟫ ≤
      ‖y - u‖ ^ 2 / 2 + l * ‖y - v‖ ^ 2 +
      2 * (l*A)^2 * ‖e‖ ^ 2 + l * A^2 * ‖b‖ ^ 2 -
      2 * (l*A) * (⟪e, u - r⟫ + ⟪b, v - r⟫) := by
  have he := sq_nonneg ‖(2*l*A) • e + (y - u)‖
  have hb := mul_nonneg hl (sq_nonneg ‖A • b + (y - v)‖)
  simp only [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    real_inner_smul_left, inner_sub_right, inner_add_left] at he hb ⊢
  linarith only [he, hb]

variable [CompleteSpace E]

noncomputable def remainder (f : E → ℝ) (z x : E) : ℝ :=
  f z - f x - ⟪gradient f x, z - x⟫

lemma accelerated_model {f : E → ℝ} {L B c a T : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hB : 0 ≤ B) (hT : 0 < T) (ht : T = B + c + a) (ha : 2 * L * a^2 ≤ T)
    (w z u y r x w' : E)
    (hx : T • x = B • w + c • z + a • u)
    (hw : T • w' = B • w + c • z + a • y) :
    2*T*(f w' - f r) ≤ 2*B*(f w - f r) + 2*c*(f z - f r) +
      2*a*⟪gradient f x, y - r⟫ + ‖y - u‖^2 / 2 -
      2*c*remainder f z x - 2*a*remainder f r x := by
  have h := OracleTemplate.Gradient.smooth_upper_bound hg hlip x w'
  have hs := OracleTemplate.Gradient.convex_support hc hg x w
  have hn : T • (w' - x) = a • (y - u) := by rw [smul_sub, hw, hx]; module
  have hd : T * L * ‖w' - x‖^2 ≤ ‖y - u‖^2 / 2 := by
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
  unfold remainder
  linarith only [hd, hi, mul_le_mul_of_nonneg_left h hT.le,
    mul_le_mul_of_nonneg_left hs hB, congrArg (fun t => t * (f x - f r)) ht]

lemma accelerated_energy {f : E → ℝ} {L B c A T l : ℝ}
    (hc : ConvexOn ℝ Set.univ f) (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hB : 0 ≤ B) (hl : 0 ≤ l) (hT : 0 < T) (ht : T = B + c + l*A)
    (ha : 2 * L * (l*A)^2 ≤ T) (w z u y r x w' v e b : E)
    (hx : T • x = B • w + c • z + (l*A) • u)
    (hw : T • w' = B • w + c • z + (l*A) • y)
    (hy : y - u + l • (y - v) = -((l*A) • (gradient f x + (e + b)))) :
    2*T*(f w' - f r) + (1+l)*‖y - r‖^2 ≤
      2*B*(f w - f r) + ‖u - r‖^2 + 2*c*(f z - f r) + l*‖v - r‖^2 +
      2*(l*A)^2*‖e‖^2 + l*A^2*‖b‖^2 -
      2*(l*A)*(⟪e, u - r⟫ + ⟪b, v - r⟫) -
      2*c*remainder f z x - 2*(l*A)*remainder f r x := by
  have h := momentum_identity _ _ _ r _ _ _ hy
  rw [inner_add_left] at h
  linarith only [h, accelerated_model hc hg hlip hB hT ht ha w z u y r x w' hx hw,
    pay_errors u v y r e b A l hl]

end LongTails.Proofs.LocalAcceleration
