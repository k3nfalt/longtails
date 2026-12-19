import LongTails.Proofs.PointwiseSospJetBounds
import LongTails.Proofs.PointwiseSospCancellation
import LongTails.Proofs.RelativeHessianOracle

namespace LongTails.Proofs.PointwiseSospLocalized

open PointwiseSospChain PointwiseSospJetBounds ThirdOrderAffineCalculus
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {m : ℕ} {v : Fin (m + 1) → E} {R : ℝ}

noncomputable def perturb (R : ℝ) (v : Fin (m + 1) → E) (x : E) : ℝ :=
  RelativeHessianCutoffSpatial.value R x * chain v x

noncomputable def value (R : ℝ) (v : Fin (m + 1) → E) (x : E) : ℝ :=
  perturb R v x + FullGeneralizedSmoothZeroQuery.quadratic 1 0 x

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma perturb_smooth (R : ℝ) (v : Fin (m + 1) → E) : ContDiff ℝ 3 (perturb R v) :=
  (RelativeHessianCutoffSpatial.smooth _).mul (chain_smooth _)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma smooth (R : ℝ) (v : Fin (m + 1) → E) : ContDiff ℝ 3 (value R v) :=
  (perturb_smooth R v).add (RelativeHessianGuard.quadratic_smooth 1)

lemma grad_eq (R : ℝ) (v : Fin (m + 1) → E) (x : E) :
    gradient (value R v) x = gradient (perturb R v) x + x := by
  simpa only [one_mul, one_smul, RelativeHessianGuard.quadratic_gradient] using!
    combination_gradient (perturb_smooth R v) (RelativeHessianGuard.quadratic_smooth 1) 1 1 x

lemma third_eq (R : ℝ) (v : Fin (m + 1) → E) (x : E) :
    fderiv ℝ (fderiv ℝ (gradient (value R v))) x =
      fderiv ℝ (fderiv ℝ (gradient (perturb R v))) x := by
  simpa only [one_mul, one_smul, RelativeHessianGuard.quadratic_third, add_zero] using!
    combination_third (perturb_smooth R v) (RelativeHessianGuard.quadratic_smooth 1) 1 1 x

lemma inside (hr : 0 < R) (v : Fin (m + 1) → E) (x : E) (hx : ‖x‖ ≤ R) :
    gradient (value R v) x = gradient (chain v) x + x ∧
    (∀ u, fderiv ℝ (gradient (value R v)) x u = fderiv ℝ (gradient (chain v)) x u + u) ∧
    fderiv ℝ (fderiv ℝ (gradient (value R v))) x =
      fderiv ℝ (fderiv ℝ (gradient (chain v))) x := by
  obtain ⟨hc,hg,hh,ht⟩ := RelativeHessianCutoffSpatial.inside_jets hr x hx
  have hf := RelativeHessianCutoffSpatial.smooth (E := E) R
  have hu := chain_smooth v
  refine ⟨?_, ?_, ?_⟩
  · rw [grad_eq]
    unfold perturb
    rw [ProductCompositionJets.product_gradient hf hu]
    simp [hc, hg]
  · intro u
    have hd := ((GradientDependentLocal.derivative_chain (perturb_smooth R v)).2.1 x).add
      (hasFDerivAt_id x)
    rw [show gradient (value R v) = fun y => gradient (perturb R v) y + y from funext (grad_eq R v)]
    change fderiv ℝ (gradient (perturb R v) + id) x u = _
    rw [hd.fderiv, add_apply]
    unfold perturb
    rw [ProductCompositionJets.product_hessian_apply hf hu]
    simp [hc, hg, hh]
  · rw [third_eq]
    ext u w
    unfold perturb
    rw [ProductCompositionJets.product_third_apply hf hu]
    simp [hc, hg, hh, ht]

omit [InnerProductSpace ℝ E] [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma cutoff_le (R : ℝ) (x : E) : |RelativeHessianCutoffSpatial.value R x| ≤ 1 := by
  have h := RelativeHessianCutoff.bounds (RelativeHessianCutoffSpatial.argument R x)
  exact (abs_of_nonneg h.1).trans_le h.2

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma gap (R : ℝ) (v : Fin (m + 1) → E) (x : E) :
    value R v 0 - value R v x ≤ 2 ^ 77 * (m + 1 : ℕ) := by
  have hb (y : E) : |perturb R v y| ≤ 2 ^ 76 * (m + 1 : ℕ) := by
    rw [perturb, abs_mul]
    exact (mul_le_mul (cutoff_le R y) (value_bound v y) (abs_nonneg _) (by norm_num)).trans_eq
      (one_mul _)
  simp only [value, FullGeneralizedSmoothZeroQuery.quadratic, sub_zero, norm_zero]
  nlinarith [(abs_le.mp (hb 0)).2, (abs_le.mp (hb x)).1]

lemma large {m : ℕ} (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R) : 1 ≤ R := by
  have hc : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  linarith

lemma count_ratio (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R) (k : ℕ) (hk : 1 ≤ k) :
    ((m + 1 : ℕ) : ℝ) / R ^ k ≤ 1 / 2 ^ 170 := by
  have h := large hr
  have hp : 0 < R := by linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith [le_self_pow₀ h (by omega : k ≠ 0)]

lemma perturb_grad (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R) (hv : Orthonormal ℝ v) (x : E) :
    ‖gradient (perturb R v) x‖ ≤ 2 ^ 151 * (m + 1 : ℕ) := by
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one (large hr)
  have hcut := (RelativeHessianCutoffBounds.bounds hp x).1
  have h1 := (chain_bound hv x).1
  unfold perturb
  rw [ProductCompositionJets.product_gradient (RelativeHessianCutoffSpatial.smooth _) (chain_smooth v)]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  have hc : 2 ^ 32 / R ≤ (2 : ℝ) ^ 32 :=
    div_le_self (by positivity) (large hr)
  apply (add_le_add (mul_le_mul (cutoff_le R x) h1 (norm_nonneg _) (by norm_num))
    (mul_le_mul (value_bound v x) (hcut.trans hc) (norm_nonneg _) (by positivity))).trans
  linarith [show (0 : ℝ) ≤ (m + 1 : ℕ) by positivity]

lemma absolute (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R) (hv : Orthonormal ℝ v) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (value R v))) x‖ ≤ (2 : ℝ) ^ 154 := by
  have hp : 0 < R := lt_of_lt_of_le zero_lt_one (large hr)
  have hcut := RelativeHessianCutoffBounds.bounds hp x
  obtain ⟨hg, hh⟩ := chain_bound hv x
  have ht := chain_third hv x
  have hc := value_bound v x
  have hb := cutoff_le R x
  rw [third_eq]
  apply (ProductCompositionJets.product_third_norm (RelativeHessianCutoffSpatial.smooth R)
    (chain_smooth v) x).trans
  calc
    _ ≤ 1 * 2 ^ 153 + (2 ^ 76 * (m + 1 : ℕ)) * (2 ^ 32 / R ^ 3) +
        3 * (2 ^ 32 / R) * (2 ^ 150 * (m + 1 : ℕ)) +
        3 * (2 ^ 150 * (m + 1 : ℕ)) * (2 ^ 32 / R ^ 2) := by
      gcongr <;> first | assumption | exact hcut.2.2 | exact hcut.1 | exact hcut.2.1
    _ = 2 ^ 153 + 2 ^ 108 * ((m + 1 : ℕ) / R ^ 3) +
        (3 * 2 ^ 182) * ((m + 1 : ℕ) / R ^ 1) +
        (3 * 2 ^ 182) * ((m + 1 : ℕ) / R ^ 2) := by ring
    _ ≤ _ := by
      linarith only [count_ratio hr 1 le_rfl, count_ratio hr 2 (by decide), count_ratio hr 3 (by decide)]

lemma outside (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R) (hv : Orthonormal ℝ v)
    (x : E) (hx : R ≤ ‖x‖) : R / 2 ≤ ‖gradient (value R v) x‖ := by
  have ht := perturb_grad hr hv x
  have he : x = gradient (value R v) x - gradient (perturb R v) x := by
    rw [grad_eq]
    abel
  have hh : ‖x‖ ≤ ‖gradient (value R v) x‖ + ‖gradient (perturb R v) x‖ :=
    (congrArg (fun y => ‖y‖) he).trans_le (norm_sub_le _ _)
  linarith [large hr]

lemma relative (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R) (hv : Orthonormal ℝ v) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (value R v))) x‖ ≤
      2 ^ 160 * ‖gradient (value R v) x‖ := by
  by_cases hg : ‖gradient (value R v) x‖ ≤ 1 / 20
  · have hx : ‖x‖ ≤ R := by
      by_contra! hn
      linarith [outside hr hv x hn.le, large hr]
    obtain ⟨he, _, ht⟩ := inside (lt_of_lt_of_le zero_lt_one (large hr)) v x hx
    rw [he] at hg
    rw [ht, PointwiseSospCancellation.small_zero hv x hg]
    have hz : ‖(0 : E →L[ℝ] E →L[ℝ] E)‖ = 0 := @norm_zero (E →L[ℝ] E →L[ℝ] E) _
    rw [hz]
    positivity
  linarith only [hg, absolute hr hv x]

lemma hidden (hr : 2 ^ 170 * (m + 1 : ℕ) ≤ R) (hv : Orthonormal ℝ v)
    (x : E) (hx : ‖x‖ ≤ R) (hex : ∃ i, |⟪v i, x⟫| ≤ 13 / 20) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪fderiv ℝ (gradient (value R v)) x w, w⟫ ≤ -1 := by
  obtain ⟨w,hw,hh⟩ := hidden_curvature hv x hex
  refine ⟨w,hw,?_⟩
  rw [(inside (lt_of_lt_of_le zero_lt_one (large hr)) v x hx).2.1,
    inner_add_left, real_inner_self_eq_norm_sq, hw]
  linarith

end LongTails.Proofs.PointwiseSospLocalized
