import LongTails.Proofs.PointwiseSospChain

namespace LongTails.Proofs.PointwiseSospCancellation

open PointwiseSospChain PointwiseSospProfiles PointwiseSospLinks ThirdOrderAffineCalculus
open scoped RealInnerProductSpace

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] {v : Fin (m + 1) → E}

lemma link_zero (a : Profile) (u v x : E) (hg : a.g ⟪u, x⟫ = 0)
    (hh : a.h ⟪u, x⟫ = 0) (hj : a.j ⟪u, x⟫ = 0)
    (hc : well.j ⟪v, x⟫ - a.f ⟪u, x⟫ * reward.j ⟪v, x⟫ = 0) :
    fderiv ℝ (fderiv ℝ (gradient (link a u v))) x = 0 := by
  ext y z
  unfold link
  rw [difference_third (RidgeJets.smooth well.smooth _)
    ((RidgeJets.smooth a.smooth _).mul (RidgeJets.smooth reward.smooth _))]
  rw [sub_apply, sub_apply,
    ProductCompositionJets.product_third_apply (RidgeJets.smooth a.smooth _)
      (RidgeJets.smooth reward.smooth _)]
  simp only [zero_apply, RidgeJets.gradient_eq a.d₁, RidgeJets.hessian_apply a.smooth a.d₁ a.d₂,
    RidgeJets.third_apply a.smooth a.d₁ a.d₂ a.d₃,
    RidgeJets.third_apply well.smooth well.d₁ well.d₂ well.d₃,
    RidgeJets.third_apply reward.smooth reward.d₁ reward.d₂ reward.d₃,
    hg, hh, hj, zero_mul, zero_smul, inner_zero_left, smul_zero, add_zero, RidgeJets.value,
    sub_eq_zero.mp hc]
  module

lemma small_zero (hv : Orthonormal ℝ v) (x : E)
    (hg : ‖gradient (chain v) x + x‖ ≤ 1 / 20) :
    fderiv ℝ (fderiv ℝ (gradient (chain v))) x = 0 := by
  have hcoord (i : Fin (m + 1)) :
      |⟪v i, x⟫ + well.g ⟪v i, x⟫ - incoming v x i * reward.g ⟪v i, x⟫ -
        trigger.g ⟪v i, x⟫ * weight v x i| ≤ 1 / 20 := by
    have h := abs_real_inner_le_norm (gradient (chain v) x + x) (v i)
    rw [hv.norm_eq_one, mul_one, inner_add_left, grad hv, real_inner_comm (v i) x] at h
    convert h.trans hg using 2
    ring
  have hs (i : Fin (m + 1)) :=
    trigger_quiet (incoming_nonneg v x i) (weight_nonneg v x i) (hcoord i)
  unfold chain
  rw [sum_third _ (fun i _ => node_smooth v i)]
  apply Finset.sum_eq_zero
  intro i _
  have hswitch :
      ((switch i).f ⟪v (prev i), x⟫ = 0 ∨ (switch i).f ⟪v (prev i), x⟫ = 1) ∧
      (switch i).g ⟪v (prev i), x⟫ = 0 ∧ (switch i).h ⟪v (prev i), x⟫ = 0 ∧
      (switch i).j ⟪v (prev i), x⟫ = 0 := by
    unfold switch
    split_ifs
    · simp [quad]
    · exact hs _
  have h := hcoord i
  rw [(hs i).2.1, zero_mul, sub_zero] at h
  exact link_zero _ _ _ _ hswitch.2.1 hswitch.2.2.1 hswitch.2.2.2 (quiet hswitch.1 h)

end LongTails.Proofs.PointwiseSospCancellation
