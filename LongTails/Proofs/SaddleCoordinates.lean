import LongTails.Proofs.SaddleOverlay

namespace LongTails.Proofs.SaddleCoordinates

open SaddleProfiles SaddleOverlay ThirdOrderAffineCalculus
open scoped RealInnerProductSpace BigOperators Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {m : ℕ} {v : Fin (m + 1) → E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma coordinate_sums (hv : Orthonormal ℝ v) (j : Fin (m + 1)) :
    (∑ i : Fin m, ⟪v i.castSucc, v j⟫) ≤ 1 ∧ (∑ i : Fin m, ⟪v i.succ, v j⟫) ≤ 1 := by
  classical
  have h (i) : 0 ≤ ⟪v i, v j⟫ := by rw [orthonormal_iff_ite.mp hv]; split <;> norm_num
  have he : ∑ i, ⟪v i, v j⟫ = 1 := by simp [orthonormal_iff_ite.mp hv]
  constructor
  · rw [Fin.sum_univ_castSucc] at he
    linarith [h (Fin.last m)]
  · rw [Fin.sum_univ_succ] at he
    linarith [h 0]

lemma coordinate_gradient (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1)) :
    |⟪gradient (overlay v) x, v j⟫| ≤ 1 / 10 := by
  classical
  let z := K • x
  have he (i : Fin m) : |⟪gradient (link (v i.castSucc) (v i.succ)) z, v j⟫| ≤
      2 ^ 65 * (⟪v i.castSucc, v j⟫ + ⟪v i.succ, v j⟫) := by
    have hm := (abs_real_inner_le_norm (gradient (link (v i.castSucc) (v i.succ)) z) (v j))
    rw [hv.norm_eq_one, mul_one] at hm
    have hb := hm.trans (link_bounds _ _ _ (hv.norm_eq_one _).le (hv.norm_eq_one _).le).1
    rw [orthonormal_iff_ite.mp hv, orthonormal_iff_ite.mp hv]
    by_cases h₁ : i.castSucc = j
    · rw [ite_eq_left h₁]
      split <;> linarith
    rw [ite_eq_right h₁]
    by_cases h₂ : i.succ = j
    · rw [ite_eq_left h₂]
      linarith
    · unfold link
      rw [ProductCompositionJets.product_gradient (RidgeJets.smooth switch_smooth _)
        (RidgeJets.smooth rise_smooth _)]
      simp [RidgeJets.gradient_eq switch_first, RidgeJets.gradient_eq rise_first,
        inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp hv, h₁, h₂]
  have hb : |⟪gradient (raw v) z, v j⟫| ≤ 2 ^ 67 := by
    rw [raw_gradient, inner_add_left, sum_inner]
    apply (abs_add_le _ _).trans
    have ha := abs_real_inner_le_norm (rise₁ ⟪v 0, z⟫ • v 0) (v j)
    rw [norm_smul, hv.norm_eq_one, hv.norm_eq_one, Real.norm_eq_abs, mul_one, mul_one] at ha
    have hs := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
      (Finset.sum_le_sum (fun (i : Fin m) _ => he i))
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
    obtain ⟨hl, hr⟩ := coordinate_sums hv j
    linarith [(rise_bounds ⟪v 0, z⟫).2.2.1]
  unfold overlay
  rw [scale_gradient (raw_smooth _), real_inner_smul_left, abs_mul]
  unfold z at hb
  rw [show |1 / K ^ 2 * K| = 1 / 2 ^ 80 by norm_num [K]]
  linarith

lemma link_diagonal (hv : Orthonormal ℝ v) (x : E) (i : Fin m) (j : Fin (m + 1)) :
    ⟪fderiv ℝ (gradient (link (v i.castSucc) (v i.succ))) x (v j), v j⟫ =
      (if i.succ = j then switch ⟪v i.castSucc, x⟫ * rise₂ ⟪v j, x⟫ else 0) +
      (if i.castSucc = j then rise ⟪v i.succ, x⟫ * switch₂ ⟪v j, x⟫ else 0) := by
  classical
  have hne : i.castSucc ≠ i.succ := by intro h; have := congrArg Fin.val h; simp at this
  unfold link
  rw [ProductCompositionJets.product_hessian_apply (RidgeJets.smooth switch_smooth _)
    (RidgeJets.smooth rise_smooth _)]
  simp only [RidgeJets.gradient_eq switch_first, RidgeJets.gradient_eq rise_first,
    RidgeJets.hessian_apply switch_smooth switch_first switch_second,
    RidgeJets.hessian_apply rise_smooth rise_first rise_second, RidgeJets.value,
    inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp hv]
  by_cases h₁ : i.castSucc = j
  · subst j
    simp [hne.symm]
  by_cases h₂ : i.succ = j
  · subst j
    simp [hne]
  simp [h₁, h₂]

lemma raw_curvature (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1))
    (hj : |⟪v j, x⟫| ≤ 3 / 20) (hprev : ∀ i < j, 3 / 20 < |⟪v i, x⟫|) :
    24 ≤ ⟪fderiv ℝ (gradient (raw v)) x (v j), v j⟫ := by
  classical
  have hr := rise_curvature hj
  have hs := switch_curvature hj
  let D := fun i : Fin m => ⟪fderiv ℝ (gradient (link (v i.castSucc) (v i.succ))) x (v j), v j⟫
  have hd (i : Fin m) : 0 ≤ D i := by
    unfold D
    rw [link_diagonal hv]
    have h₁ := mul_nonneg (switch_bounds ⟪v i.castSucc, x⟫).1 (show 0 ≤ rise₂ ⟪v j, x⟫ by linarith)
    have h₂ := mul_nonneg (rise_bounds ⟪v i.succ, x⟫).1 hs
    split_ifs <;> linarith
  rw [raw_hessian, add_apply, sum_apply, inner_add_left, sum_inner,
    RidgeJets.hessian_apply rise_smooth rise_first rise_second, real_inner_smul_left,
    orthonormal_iff_ite.mp hv]
  rcases Fin.eq_zero_or_eq_succ j with hz | ⟨k, rfl⟩
  · subst j
    simp only [ite_true, mul_one]
    exact le_add_of_le_of_nonneg (by linarith) (Finset.sum_nonneg (fun i _ => hd i))
  · have hsuc : (0 : Fin (m + 1)) ≠ k.succ := (Fin.succ_ne_zero k).symm
    simp only [hsuc, ite_false, mul_zero, zero_add]
    apply le_trans _ (Finset.single_le_sum (f := D) (fun i _ => hd i) (Finset.mem_univ k))
    have hgate := switch_on (hprev k.castSucc (by simp)).le
    have hne : k.castSucc ≠ k.succ := by intro h; have := congrArg Fin.val h; simp at this
    unfold D
    rw [link_diagonal hv]
    simp only [ite_true, hne, ite_false, add_zero]
    nlinarith

omit [FiniteDimensional ℝ E] in
lemma flat_jets (v : Fin (m + 1) → E) (x : E) (hx : ∀ i, 1 / 5 ≤ |⟪v i, x⟫|) :
    gradient (overlay v) x = 0 ∧ fderiv ℝ (fderiv ℝ (gradient (overlay v))) x = 0 := by
  have h (i) : ∀ᶠ y in 𝓝 x,
      switch ⟪v i, K • y⟫ = switch ⟪v i, K • x⟫ ∧
        rise ⟪v i, K • y⟫ = rise ⟪v i, K • x⟫ := by
    have hc : Continuous (fun y : E => ⟪v i, K • y⟫) := by fun_prop
    have hbig : 4 < |⟪v i, K • x⟫| := by
      rw [inner_smul_right, abs_mul, abs_of_pos (show 0 < K by unfold K; positivity)]
      unfold K
      linarith [hx i]
    rcases lt_or_gt_of_ne (show ⟪v i, K • x⟫ ≠ 0 from abs_pos.mp (by linarith)) with hn | hn
    · have hx' : ⟪v i, K • x⟫ < -4 := by rw [abs_of_neg hn] at hbig; linarith
      filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hx')] with y hy
      change ⟪v i, K • y⟫ < -4 at hy
      obtain ⟨ha, hb⟩ := plateau (show 4 ≤ |⟪v i, K • y⟫| by linarith [neg_le_abs ⟪v i, K • y⟫])
      simp [ha, hb, (plateau hbig.le).1, (plateau hbig.le).2, not_lt.mpr hn.le,
        not_lt.mpr (show ⟪v i, K • y⟫ ≤ 0 by linarith)]
    · have hx' : 4 < ⟪v i, K • x⟫ := by rwa [abs_of_pos hn] at hbig
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hx')] with y hy
      change 4 < ⟪v i, K • y⟫ at hy
      obtain ⟨ha, hb⟩ := plateau (show 4 ≤ |⟪v i, K • y⟫| by linarith [le_abs_self ⟪v i, K • y⟫])
      simp [ha, hb, (plateau hbig.le).1, (plateau hbig.le).2, hn, show 0 < ⟪v i, K • y⟫ by linarith]
  have he : overlay v =ᶠ[𝓝 x] fun _ => overlay v x := by
    filter_upwards [Filter.eventually_all.mpr h] with y hy
    unfold overlay raw links link RidgeJets.value
    simp_rw [fun i => (hy i).1, fun i => (hy i).2]
  obtain ⟨_, hg, _, ht⟩ := local_jets_eq he
  rw [hg, ht]
  simp [gradient]

end LongTails.Proofs.SaddleCoordinates
