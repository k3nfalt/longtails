import LongTails.Proofs.PointwiseSospChain

namespace LongTails.Proofs.PointwiseSospJetBounds

open scoped RealInnerProductSpace
open PointwiseSospProfiles PointwiseSospChain PointwiseSospLinks PointwiseSospWells
open ThirdOrderAffineCalculus RelativeHessianJetBounds RelativeHessianGuard

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {m : ℕ} {v : Fin (m + 1) → E}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma node_value (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) :
    |node v i x| ≤ 2 ^ 76 := by
  have hs : |incoming v x i| ≤ 2 := by
    unfold incoming switch
    split_ifs
    · norm_num [quad]
    · unfold trigger evenPart plus mirror latch
      dsimp
      rw [abs_le]
      constructor <;> linarith [RelativeHessianGate.gate_bounds (⟪v (prev i), x⟫ - 1 / 2),
        RelativeHessianGate.gate_bounds (-⟪v (prev i), x⟫ - 1 / 2)]
  change |well.f ⟪v i, x⟫ - incoming v x i * reward.f ⟪v i, x⟫| ≤ _
  apply (abs_sub _ _).trans
  rw [abs_mul]
  have hh := mul_le_mul hs (reward_bound ⟪v i, x⟫).1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  linarith [(well_bound ⟪v i, x⟫).1]

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
lemma value_bound (v : Fin (m + 1) → E) (x : E) : |chain v x| ≤ 2 ^ 76 * (m + 1 : ℕ) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa [mul_comm] using Finset.sum_le_sum
    (s := Finset.univ) (fun i _ => node_value v x i)

omit [FiniteDimensional ℝ E] in
lemma ridge_bound (a : Profile) (u x : E) (hu : ‖u‖ ≤ 1)
    (ha : Bounded a ⟪u, x⟫ (2 ^ 73)) :
    |RidgeJets.value a.f u x| ≤ 2 ^ 73 ∧
    ‖gradient (RidgeJets.value a.f u) x‖ ≤ 2 ^ 73 ∧
    ‖fderiv ℝ (gradient (RidgeJets.value a.f u)) x‖ ≤ 2 ^ 73 := by
  refine ⟨ha.1, ?_, RidgeJets.hessian_norm a.smooth a.d₁ a.d₂ _ _ (by positivity) hu ha.2.2.1⟩
  rw [RidgeJets.gradient_eq a.d₁, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul ha.2.1 hu (norm_nonneg _) (by positivity)).trans_eq (mul_one _)

lemma link_bound (a : Profile) (u w x : E) (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1)
    (ha : Bounded a ⟪u, x⟫ (2 ^ 73)) :
    ‖gradient (link a u w) x‖ ≤ 2 ^ 150 ∧
    ‖fderiv ℝ (gradient (link a u w)) x‖ ≤ 2 ^ 150 := by
  have hf := RidgeJets.smooth a.smooth u
  have hg := RidgeJets.smooth reward.smooth w
  have hb := ridge_bound a u x hu ha
  have hr := ridge_bound reward w x hw (reward_bound _)
  have hwell := ridge_bound well w x hw ((well_bound _).weaken (by norm_num))
  unfold link
  rw [difference_gradient (RidgeJets.smooth well.smooth w) (hf.mul hg),
    difference_hessian (RidgeJets.smooth well.smooth w) (hf.mul hg)]
  have h1 := ProductCompositionJets.product_gradient_bound hf hg x
    (by norm_num : (0 : ℝ) ≤ 2 ^ 73) ⟨hb.1, hr.1⟩ ⟨hb.2.1, hr.2.1⟩
  have h2 := ProductCompositionJets.product_hessian_bound hf hg x
    (by norm_num : (0 : ℝ) ≤ 2 ^ 73) ⟨hb.1, hr.1⟩ ⟨hb.2.1, hr.2.1⟩ ⟨hb.2.2, hr.2.2⟩
  exact ⟨(norm_sub_le _ _).trans ((add_le_add hwell.2.1 h1).trans (by norm_num)),
    (norm_sub_le _ _).trans ((add_le_add hwell.2.2 h2).trans (by norm_num))⟩

lemma chain_bound (hv : Orthonormal ℝ v) (x : E) :
    ‖gradient (chain v) x‖ ≤ 2 ^ 150 * (m + 1 : ℕ) ∧
    ‖fderiv ℝ (gradient (chain v)) x‖ ≤ 2 ^ 150 * (m + 1 : ℕ) := by
  have hn (i : Fin (m + 1)) :
      ‖gradient (node v i) x‖ ≤ 2 ^ 150 ∧
      ‖fderiv ℝ (gradient (node v i)) x‖ ≤ 2 ^ 150 :=
    link_bound _ _ _ _ (hv.norm_eq_one _).le (hv.norm_eq_one _).le (switch_bound _ _)
  unfold chain
  rw [sum_gradient _ (fun i _ => node_smooth v i), sum_hessian _ (fun i _ => node_smooth v i)]
  constructor
  · refine (norm_sum_le _ _).trans ?_
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hn i).1)
  · refine (norm_sum_le _ _).trans ?_
    simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (hn i).2)

lemma link_third (a : Profile) (b c x u w : E) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (ha : Bounded a ⟪b, x⟫ (2 ^ 73)) :
    ‖fderiv ℝ (fderiv ℝ (gradient (link a b c))) x u w‖ ≤
      2 ^ 150 * energy b c u * energy b c w := by
  have hU : 0 ≤ energy b c u := by unfold energy; positivity
  have hV : 0 ≤ energy b c w := by unfold energy; positivity
  have hbu : |⟪b, u⟫| ≤ energy b c u := le_add_of_nonneg_right (abs_nonneg _)
  have hbw : |⟪b, w⟫| ≤ energy b c w := le_add_of_nonneg_right (abs_nonneg _)
  have hcu : |⟪c, u⟫| ≤ energy b c u := le_add_of_nonneg_left (abs_nonneg _)
  have hcw : |⟪c, w⟫| ≤ energy b c w := le_add_of_nonneg_left (abs_nonneg _)
  have hr := reward_bound ⟪c, x⟫
  have hw := well_bound ⟪c, x⟫
  obtain ⟨a0,a1,a2,a3,a4,a5,a6,a7⟩ := RidgeJets.jet_bounds a.smooth a.d₁ a.d₂ a.d₃ b x u w
    (by norm_num : (0 : ℝ) ≤ 2 ^ 73) hU hV hb hbu hbw ha.1 ha.2.1 ha.2.2.1 ha.2.2.2
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7⟩ := RidgeJets.jet_bounds reward.smooth reward.d₁ reward.d₂
    reward.d₃ c x u w (by norm_num : (0 : ℝ) ≤ 2 ^ 73) hU hV hc hcu hcw hr.1 hr.2.1 hr.2.2.1 hr.2.2.2
  obtain ⟨_,_,_,_,_,_,_,w7⟩ := RidgeJets.jet_bounds well.smooth well.d₁ well.d₂ well.d₃ c x u w
    (by norm_num : (0 : ℝ) ≤ 2 ^ 33) hU hV hc hcu hcw hw.1 hw.2.1 hw.2.2.1 hw.2.2.2
  have h := ProductCompositionJets.product_third_bound (RidgeJets.smooth a.smooth b)
    (RidgeJets.smooth reward.smooth c) x u w (by norm_num : (0 : ℝ) ≤ 2 ^ 73) hU hV
    ⟨a0,r0⟩ ⟨a1,r1⟩ ⟨a2,r2⟩ ⟨a3,r3⟩ ⟨a4,r4⟩ ⟨a5,r5⟩ ⟨a6,r6⟩ ⟨a7,r7⟩
  unfold link
  rw [difference_third (RidgeJets.smooth well.smooth c)
    ((RidgeJets.smooth a.smooth b).mul (RidgeJets.smooth reward.smooth c))]
  simp only [sub_apply]
  exact (norm_sub_le _ _).trans ((add_le_add w7 h).trans (by linarith [mul_nonneg hU hV]))

lemma chain_third (hv : Orthonormal ℝ v) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (chain v))) x‖ ≤ 2 ^ 153 := by
  have hen (u : E) :
      ∑ i, energy (v (prev i)) (v i) u ^ 2 ≤ 8 * ‖u‖ ^ 2 := by
    rw [Fin.sum_univ_succ]
    simp only [prev_succ]
    have h := RelativeHessianJetBounds.chain_energy v (RelativeHessianGuard.bessel hv) u
    have hp : prev (0 : Fin (m + 1)) = 0 := rfl
    have ha := abs_real_inner_le_norm (v 0) u
    rw [hv.norm_eq_one, one_mul] at ha
    have hh := pow_le_pow_left₀ (abs_nonneg _) ha 2
    rw [sq_abs] at hh
    rw [hp]
    linarith [energy_square (v 0) (v 0) u]
  unfold chain
  rw [sum_third _ (fun i _ => node_smooth v i)]
  have h := SparseTensorBounds.sum_tensor_bound
    (fun i => fderiv ℝ (fderiv ℝ (gradient (node v i))) x)
    (fun i => energy (v (prev i)) (v i))
    (by norm_num : (0 : ℝ) ≤ 2 ^ 150) (by norm_num : (0 : ℝ) ≤ 8) hen
    (fun i u w => link_third _ _ _ _ _ _ (hv.norm_eq_one _).le (hv.norm_eq_one _).le
      (switch_bound i _))
  exact h.trans (by norm_num)

end LongTails.Proofs.PointwiseSospJetBounds
