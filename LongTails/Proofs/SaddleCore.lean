import LongTails.Proofs.SaddleCoordinates

namespace LongTails.Proofs.SaddleCore

open SaddleOverlay SaddleCoordinates RelativeHessianGeometry RelativeHessianArctan
open RelativeHessianGate ThirdOrderAffineCalculus
open scoped RealInnerProductSpace BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {m : ℕ} {v : Fin (m + 1) → E}

noncomputable def core (v : Fin (m + 1) → E) (x : E) : ℝ := RelativeHessianGuard.value v x - overlay v x

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma smooth (v : Fin (m + 1) → E) : ContDiff ℝ 3 (core v) :=
  (RelativeHessianGuard.smooth v).sub (SaddleOverlay.smooth v)

lemma gradient_floor (hv : Orthonormal ℝ v) (x : E) (hex : ∃ i, |⟪v i, x⟫| ≤ 1 / 5) :
    1 / 2 ≤ ‖gradient (core v) x‖ := by
  classical
  let s := Finset.univ.filter (fun i => |⟪v i, x⟫| ≤ 1 / 5)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := s.min' hs
  have hj := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hprev (i) (hi : i < j) : 1 / 5 < |⟪v i, x⟫| := by
    by_contra! hn
    exact (not_le_of_gt hi) (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  have h := RelativeHessianFirstSmall.first_small hv x j hj hprev
  have hc := (abs_le.mp (coordinate_gradient hv x j)).1
  have hn := (abs_le.mp (abs_real_inner_le_norm (gradient (core v) x) (v j))).1
  rw [hv.norm_eq_one, mul_one] at hn
  have he : ⟪gradient (core v) x, v j⟫ =
      ⟪gradient (RelativeHessianGuard.value v) x, v j⟫ - ⟪gradient (overlay v) x, v j⟫ := by
    unfold core
    rw [difference_gradient (RelativeHessianGuard.smooth v) (SaddleOverlay.smooth v), inner_sub_left]
  linarith

lemma base_link (hv : Orthonormal ℝ v) (x : E) (i : Fin m) (j : Fin (m + 1))
    (hj : |⟪v j, x⟫| ≤ 1 / 10) :
    ⟪fderiv ℝ (gradient (edge (v i.castSucc) (v i.succ))) x (v j), v j⟫ ≤ 4 * ⟪v i.succ, v j⟫ := by
  classical
  unfold edge
  rw [difference_hessian
    ((RidgeJets.smooth gate_contDiff _).mul (RidgeJets.smooth profile_contDiff _))
    ((RidgeJets.smooth gate_contDiff _).mul (RidgeJets.smooth profile_contDiff _))]
  simp only [sub_apply, inner_sub_left]
  rw [ProductCompositionJets.product_hessian_apply (RidgeJets.smooth gate_contDiff _)
    (RidgeJets.smooth profile_contDiff _),
    ProductCompositionJets.product_hessian_apply (RidgeJets.smooth gate_contDiff _)
    (RidgeJets.smooth profile_contDiff _)]
  simp only [RidgeJets.hessian_apply gate_contDiff gate_hasDerivAt gateSlope_hasDerivAt,
    RidgeJets.hessian_apply profile_contDiff profile_derivative density_derivative,
    RidgeJets.gradient_eq gate_hasDerivAt, RidgeJets.gradient_eq profile_derivative,
    RidgeJets.value, inner_add_left, real_inner_smul_left, inner_neg_left, orthonormal_iff_ite.mp hv]
  have hne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  by_cases ha : i.castSucc = j
  · subst j
    obtain ⟨_, h₁, h₂, _⟩ := gate_flat (abs_le.mp hj).2
    obtain ⟨_, h₃, h₄, _⟩ := gate_flat (show -⟪v i.castSucc, x⟫ ≤ 1 / 10 by
      linarith [(abs_le.mp hj).1])
    simp [hne.symm, h₁, h₂, h₃, h₄]
  by_cases hb : i.succ = j
  · have hu (s t : ℝ) : |gate s * densitySlope t| ≤ 2 := by
      rw [abs_mul, abs_of_nonneg (gate_bounds _).1]
      exact (mul_le_mul (gate_bounds _).2 (profile_jet_bounds _).2.1
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    simp [ha, hb]
    linarith [(abs_le.mp (hu (-⟪v i.castSucc, x⟫) (-⟪v j, x⟫))).2,
      (abs_le.mp (hu ⟪v i.castSucc, x⟫ ⟪v j, x⟫)).1]
  simp [ha, hb]

lemma base_diagonal (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1))
    (hj : |⟪v j, x⟫| ≤ 1 / 10) :
    ⟪fderiv ℝ (gradient (RelativeHessianGuard.value v)) x (v j), v j⟫ ≤ 8 := by
  classical
  have hc : coefficient ≤ 2 := by
    unfold coefficient
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hq : fderiv ℝ (gradient (FullGeneralizedSmoothZeroQuery.quadratic coefficient 0)) x (v j) =
      coefficient • v j := by
    rw [show gradient (FullGeneralizedSmoothZeroQuery.quadratic coefficient (0 : E)) =
      fun y => coefficient • y from funext (RelativeHessianGuard.quadratic_gradient coefficient)]
    exact DFunLike.congr_fun ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul coefficient).fderiv (v j)
  have hh := combination_hessian (chain_smooth v) (RelativeHessianGuard.quadratic_smooth coefficient) 1 1 x
  simp only [one_mul, one_smul] at hh
  have hf := RidgeJets.smooth profile_contDiff (v 0)
  have hg : ContDiff ℝ 3 (fun y => ∑ i : Fin m, edge (v i.castSucc) (v i.succ) y) :=
    ContDiff.sum (fun i _ => edge_smooth _ _)
  have he := combination_hessian hf hg (-1) 1 x
  simp only [neg_one_mul, one_mul, neg_one_smul, one_smul,
    sum_hessian Finset.univ (fun (i : Fin m) _ => edge_smooth (v i.castSucc) (v i.succ))] at he
  have ha := RidgeJets.hessian_norm profile_contDiff profile_derivative density_derivative
    (v 0) x (by norm_num : (0 : ℝ) ≤ 2) (hv.norm_eq_one _).le (profile_jet_bounds _).2.1
  have hin := abs_real_inner_le_norm
    (fderiv ℝ (gradient (RidgeJets.value profile (v 0))) x (v j)) (v j)
  have hop := (fderiv ℝ (gradient (RidgeJets.value profile (v 0))) x).le_opNorm (v j)
  rw [hv.norm_eq_one, mul_one] at hin hop
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => base_link hv x i j hj)
  rw [← Finset.mul_sum] at hs
  unfold RelativeHessianGuard.value
  rw [hh]
  unfold chain
  rw [he]
  simp only [add_apply, neg_apply, sum_apply, hq, inner_add_left, inner_neg_left,
    sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, hv.norm_eq_one]
  linarith [(abs_le.mp hin).1, (coordinate_sums hv j).2]

lemma curvature_floor (hv : Orthonormal ℝ v) (x : E)
    (hex : ∃ i, |⟪v i, K • x⟫| ≤ 3 / 20) :
    ∃ j, ⟪v j, fderiv ℝ (gradient (core v)) x (v j)⟫ ≤ -16 := by
  classical
  let s := Finset.univ.filter (fun i => |⟪v i, K • x⟫| ≤ 3 / 20)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := s.min' hs
  have hj : |⟪v j, K • x⟫| ≤ 3 / 20 := (Finset.mem_filter.mp (Finset.min'_mem s hs)).2
  have hprev (i) (hi : i < j) : 3 / 20 < |⟪v i, K • x⟫| := by
    by_contra! hn
    exact (not_le_of_gt hi) (Finset.min'_le s i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩))
  have h := raw_curvature hv (K • x) j hj hprev
  have hj' : |⟪v j, x⟫| ≤ 1 / 10 := by
    rw [inner_smul_right, abs_mul, abs_of_pos (show 0 < K by unfold K; positivity)] at hj
    unfold K at hj
    linarith
  refine ⟨j, ?_⟩
  unfold core
  rw [real_inner_comm, difference_hessian (RelativeHessianGuard.smooth v) (SaddleOverlay.smooth v)]
  simp only [sub_apply, inner_sub_left]
  unfold overlay
  rw [scale_hessian (raw_smooth _), div_mul_cancel₀ _ (by unfold K; positivity), one_smul]
  linarith [base_diagonal hv x j hj']

lemma relative (hv : Orthonormal ℝ v) (x : E)
    (hx : ∀ i, 1 / 5 ≤ |⟪v i, x⟫|) :
    ‖fderiv ℝ (fderiv ℝ (gradient (core v))) x‖ ≤ 12 * ‖gradient (core v) x‖ := by
  obtain ⟨hg, ht⟩ := flat_jets v x hx
  unfold core
  rw [difference_third (RelativeHessianGuard.smooth v) (SaddleOverlay.smooth v),
    difference_gradient (RelativeHessianGuard.smooth v) (SaddleOverlay.smooth v), hg, ht, sub_zero, sub_zero]
  exact RelativeHessianGuard.relative_plateau hv x hx

end LongTails.Proofs.SaddleCore
