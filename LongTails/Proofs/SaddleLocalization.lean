import LongTails.Proofs.SaddleCore

namespace LongTails.Proofs.SaddleLocalization

open SaddleOverlay ThirdOrderAffineCalculus RelativeHessianGeometry RelativeHessianArctan
open scoped RealInnerProductSpace Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {m : ℕ} {v : Fin (m + 1) → E}

noncomputable section

def body (v : Fin (m + 1) → E) (x : E) := chain v x - overlay v x

def localized (R : ℝ) (v : Fin (m + 1) → E) (x : E) :=
  RelativeHessianCutoffSpatial.value R x * body v x

def value (R : ℝ) (v : Fin (m + 1) → E) (x : E) :=
  localized R v x + FullGeneralizedSmoothZeroQuery.quadratic coefficient 0 x

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma body_smooth (v : Fin (m + 1) → E) : ContDiff ℝ 3 (body v) :=
  (chain_smooth v).sub (SaddleOverlay.smooth v)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma localized_smooth (R : ℝ) (v : Fin (m + 1) → E) : ContDiff ℝ 3 (localized R v) :=
  (RelativeHessianCutoffSpatial.smooth R).mul (body_smooth v)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma smooth (R : ℝ) (v : Fin (m + 1) → E) : ContDiff ℝ 3 (value R v) :=
  (localized_smooth R v).add (RelativeHessianGuard.quadratic_smooth _)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma value_bound (v : Fin (m + 1) → E) (x : E) : |body v x| ≤ 5 * (m + 1 : ℕ) := by
  have h := RelativeHessianChainBounds.value_bound v x
  have h₁ := raw_bound v (K • x)
  unfold body overlay
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_of_pos (by unfold K; positivity : 0 < 1 / K ^ 2)]
  have hk : 1 / K ^ 2 ≤ (1 : ℝ) / 512 := by norm_num [K]
  have h₂ := mul_le_mul hk h₁ (abs_nonneg _) (by norm_num)
  linarith

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
omit [InnerProductSpace ℝ E] in
lemma cutoff_bound (R : ℝ) (x : E) : |RelativeHessianCutoffSpatial.value R x| ≤ 1 := by
  have h := RelativeHessianCutoff.bounds (RelativeHessianCutoffSpatial.argument R x)
  exact (abs_of_nonneg h.1).trans_le h.2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma gap (R : ℝ) (v : Fin (m + 1) → E) (x : E) :
    value R v 0 - value R v x ≤ 10 * (m + 1 : ℕ) := by
  have hb (z : E) : |localized R v z| ≤ 5 * (m + 1 : ℕ) := by
    unfold localized
    rw [abs_mul]
    exact (mul_le_mul (cutoff_bound R z) (value_bound v z) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hq := FullGeneralizedSmoothZeroQuery.quadratic_nonneg coefficient
    (show 0 ≤ coefficient by linarith [balance_parameters.1]) (0 : E) x
  have hz : FullGeneralizedSmoothZeroQuery.quadratic coefficient 0 (0 : E) = 0 := by
    simp [FullGeneralizedSmoothZeroQuery.quadratic]
  unfold value
  linarith [(abs_le.mp (hb 0)).2, (abs_le.mp (hb x)).1]

lemma body_bounds (hv : Orthonormal ℝ v) (x : E) :
    ‖gradient (body v) x‖ ≤ 2 ^ 53 * (m + 1 : ℕ) ∧
    ‖fderiv ℝ (gradient (body v)) x‖ ≤ 2 ^ 67 * (m + 1 : ℕ) ∧
    ‖fderiv ℝ (fderiv ℝ (gradient (body v))) x‖ ≤ 2 ^ 151 := by
  have hg := RelativeHessianChainBounds.gradient_bound v (fun i => (hv.norm_eq_one i).le) x
  have hH := RelativeHessianChainBounds.hessian_bound v (fun i => (hv.norm_eq_one i).le) x
  have hT := RelativeHessianJetBounds.chain_bound v (fun i => (hv.norm_eq_one i).le)
    (RelativeHessianGuard.bessel hv) x
  obtain ⟨ha, hb⟩ := raw_lower_jets hv (K • x)
  have hc := raw_third hv (K • x)
  have hK : 0 < K := by unfold K; positivity
  have he₁ : |1 / K ^ 2 * K| ≤ 1 / (2 : ℝ) ^ 80 := by norm_num [K]
  have he₂ : |1 / K ^ 2 * K ^ 3| ≤ (2 : ℝ) ^ 80 := by norm_num [K]
  have hn : (0 : ℝ) ≤ (m + 1 : ℕ) := by positivity
  unfold body
  rw [difference_gradient (chain_smooth v) (SaddleOverlay.smooth v),
    difference_hessian (chain_smooth v) (SaddleOverlay.smooth v),
    difference_third (chain_smooth v) (SaddleOverlay.smooth v)]
  unfold overlay
  rw [scale_gradient (raw_smooth _), scale_hessian (raw_smooth _), scale_third (raw_smooth _),
    div_mul_cancel₀ _ (pow_pos hK 2).ne', one_smul]
  refine ⟨(norm_sub_le _ _).trans ?_, (norm_sub_le _ _).trans ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    linarith [mul_le_mul he₁ ha (norm_nonneg _) (by positivity)]
  · linarith
  · rw [sub_eq_add_neg]
    apply (ContinuousLinearMap.opNorm_add_le _ _).trans
    rw [norm_neg]
    have h := norm_smul_tensor_le (1 / K ^ 2 * K ^ 3)
      (fderiv ℝ (fderiv ℝ (gradient (raw v))) (K • x))
    linarith [mul_le_mul he₂ hc (ContinuousLinearMap.opNorm_nonneg _) (by positivity)]

variable {R : ℝ}

lemma radius_big (hR : 2 ^ 75 * (m + 1 : ℕ) ≤ R) : 2 ≤ R := by
  push_cast at hR
  linarith [Nat.cast_nonneg (α := ℝ) m]

lemma outside (hv : Orthonormal ℝ v) (hR : 2 ^ 75 * (m + 1 : ℕ) ≤ R) (x : E) (hx : R ≤ ‖x‖) :
    ‖x‖ / 2 ≤ ‖gradient (value R v) x‖ := by
  have hr := radius_big hR
  have hr₀ : 0 < R := by linarith
  have hc := (RelativeHessianCutoffBounds.bounds hr₀ x).1
  have hc' : ‖gradient (RelativeHessianCutoffSpatial.value R) x‖ ≤ 2 ^ 32 :=
    hc.trans (div_le_self (by norm_num) (by linarith))
  have hb := (body_bounds hv x).1
  have hloc : ‖gradient (localized R v) x‖ ≤ 2 ^ 54 * (m + 1 : ℕ) := by
    unfold localized
    rw [ProductCompositionJets.product_gradient (RelativeHessianCutoffSpatial.smooth _) (body_smooth v)]
    apply (norm_add_le _ _).trans
    simp only [norm_smul, Real.norm_eq_abs]
    have h₁ := mul_le_mul (cutoff_bound R x) hb (norm_nonneg _) zero_le_one
    have h₂ := mul_le_mul (value_bound v x) hc' (norm_nonneg _) (by positivity)
    linarith [show (0 : ℝ) ≤ (m + 1 : ℕ) by positivity]
  have he : gradient (value R v) x = gradient (localized R v) x + coefficient • x := by
    simpa only [one_mul, one_smul, RelativeHessianGuard.quadratic_gradient] using!
      combination_gradient (localized_smooth R v) (RelativeHessianGuard.quadratic_smooth coefficient) 1 1 x
  have h := norm_sub_le (gradient (value R v) x) (gradient (localized R v) x)
  rw [show gradient (value R v) x - gradient (localized R v) x = coefficient • x by rw [he, add_sub_cancel_left],
    norm_smul, Real.norm_of_nonneg (show 0 ≤ coefficient by linarith [balance_parameters.1])] at h
  linarith [mul_le_mul_of_nonneg_right balance_parameters.1 (norm_nonneg x), norm_nonneg x]

lemma third (hv : Orthonormal ℝ v) (hR : 2 ^ 75 * (m + 1 : ℕ) ≤ R) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (value R v))) x‖ ≤ 2 ^ 152 := by
  have hr := radius_big hR
  have hr₀ : 0 < R := by linarith
  have hn : (↑(m + 1 : ℕ) : ℝ) ≤ R := by linarith [show (0 : ℝ) ≤ (m + 1 : ℕ) by positivity]
  have he : fderiv ℝ (fderiv ℝ (gradient (value R v))) x =
      fderiv ℝ (fderiv ℝ (gradient (localized R v))) x := by
    simpa only [one_mul, one_smul, RelativeHessianGuard.quadratic_third, add_zero] using!
      combination_third (localized_smooth R v) (RelativeHessianGuard.quadratic_smooth coefficient) 1 1 x
  obtain ⟨hg, hH, hT⟩ := body_bounds hv x
  obtain ⟨hc₁, hc₂, hc₃⟩ := RelativeHessianCutoffBounds.bounds hr₀ x
  have hc₂' := hc₂.trans (div_le_div_of_nonneg_left (by positivity) hr₀
    (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num : 2 ≠ 0)))
  have hc₃' := hc₃.trans (div_le_div_of_nonneg_left (by positivity) hr₀
    (le_self_pow₀ (by linarith : 1 ≤ R) (by norm_num : 3 ≠ 0)))
  rw [he]
  apply (ProductCompositionJets.product_third_norm (RelativeHessianCutoffSpatial.smooth R)
    (body_smooth v) x).trans
  calc
    _ ≤ 1 * 2 ^ 151 + 5 * R * (2 ^ 32 / R) + 3 * (2 ^ 32 / R) * (2 ^ 67 * R) +
        3 * (2 ^ 53 * R) * (2 ^ 32 / R) := by
      have hb := (value_bound v x).trans (mul_le_mul_of_nonneg_left hn (by norm_num))
      have hH' := hH.trans (mul_le_mul_of_nonneg_left hn (by positivity))
      have hg' := hg.trans (mul_le_mul_of_nonneg_left hn (by positivity))
      have hc := cutoff_bound R x
      gcongr
    _ ≤ _ := by field_simp; linarith

lemma inside (v : Fin (m + 1) → E) (hR : 0 < R) (x : E) (hx : ‖x‖ < R) :
    value R v =ᶠ[𝓝 x] SaddleCore.core v := by
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  unfold value localized body SaddleCore.core RelativeHessianGuard.value
  rw [(RelativeHessianCutoffSpatial.inside_jets hR y (le_of_lt hy)).1]
  ring

lemma relative (hv : Orthonormal ℝ v) (hR : 2 ^ 75 * (m + 1 : ℕ) ≤ R) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (value R v))) x‖ ≤ 2 ^ 153 * ‖gradient (value R v) x‖ := by
  have ht := third hv hR x
  rcases lt_or_ge ‖x‖ R with hx | hx
  · obtain ⟨_, hg, _, he⟩ := local_jets_eq (inside v (lt_of_le_of_lt (norm_nonneg x) hx) x hx)
    rw [he, hg]
    by_cases h : ∀ i, 1 / 5 ≤ |⟪v i, x⟫|
    · exact (SaddleCore.relative hv x h).trans (mul_le_mul_of_nonneg_right (by norm_num) (norm_nonneg _))
    push Not at h
    obtain ⟨i, hi⟩ := h
    rw [he] at ht
    linarith [SaddleCore.gradient_floor hv x ⟨i, hi.le⟩]
  · linarith [outside hv hR x hx, radius_big hR]

end

end LongTails.Proofs.SaddleLocalization
