import LongTails.Proofs.BarrierSaddleJets
import LongTails.Proofs.RelativeHessianCutoffBounds

namespace LongTails.Proofs.BarrierSaddleLocalization

open scoped RealInnerProductSpace Topology
open BarrierSaddleChain BarrierSaddleJets ThirdOrderAffineCalculus
open RelativeHessianGuard (quadratic_smooth quadratic_gradient quadratic_third)
open FullGeneralizedSmoothZeroQuery (quadratic)
open Filter

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {v : Fin (m + 1) → E} {R : ℝ}

noncomputable def cut (R : ℝ) (v : Fin (m + 1) → E) (x : E) :=
  RelativeHessianCutoffSpatial.value R x * chain v x

noncomputable def objective (R : ℝ) (v : Fin (m + 1) → E) (x : E) :=
  cut R v x + quadratic 1 0 x

lemma cut_smooth (R : ℝ) (v : Fin (m + 1) → E) : ContDiff ℝ 3 (cut R v) :=
  (RelativeHessianCutoffSpatial.smooth R).mul (BarrierSaddleChain.smooth v)

lemma smooth (R : ℝ) (v : Fin (m + 1) → E) : ContDiff ℝ 3 (objective R v) :=
  (cut_smooth R v).add (quadratic_smooth _)

omit [InnerProductSpace ℝ E] in
lemma cut_le (R : ℝ) (x : E) : |RelativeHessianCutoffSpatial.value R x| ≤ 1 := by
  have hh := RelativeHessianCutoff.bounds (RelativeHessianCutoffSpatial.argument R x)
  exact (abs_of_nonneg hh.1).trans_le hh.2

lemma gap (R : ℝ) (v : Fin (m + 1) → E) (x : E) :
    objective R v 0 - objective R v x ≤ 2048 * (m + 1 : ℕ) := by
  have aux (y : E) : |cut R v y| ≤ 1024 * (m + 1 : ℕ) := by
    rw [cut, abs_mul]
    exact (mul_le_mul (cut_le R y) (value_bound v y) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
  simp only [objective,quadratic,sub_zero,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
    zero_pow,mul_zero,add_zero]
  linarith [(abs_le.mp (aux 0)).2, (abs_le.mp (aux x)).1, sq_nonneg ‖x‖]

lemma high_radius (hR : 2 ^ 120 * (m + 1 : ℕ) ≤ R) : 1 ≤ R := by
  have hn : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
  linarith

lemma ratio (hR : 2 ^ 120 * (m + 1 : ℕ) ≤ R) (k : ℕ) (hk : 1 ≤ k) :
    (m + 1 : ℕ) / R ^ k ≤ (1 : ℝ) / 2 ^ 120 := by
  have hr := high_radius hR
  have hp : 0 < R := by linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [le_self_pow₀ hr (by omega : k ≠ 0)]

variable [CompleteSpace E] [FiniteDimensional ℝ E]

lemma gradient_eq (R : ℝ) (v : Fin (m + 1) → E) (x : E) :
    gradient (objective R v) x = gradient (cut R v) x + x := by
  unfold objective
  simpa only [one_mul,one_smul,quadratic_gradient] using
    combination_gradient (cut_smooth R v) (quadratic_smooth 1) 1 1 x

lemma hessian_eq (R : ℝ) (v : Fin (m + 1) → E) (x w : E) :
    fderiv ℝ (gradient (objective R v)) x w = fderiv ℝ (gradient (cut R v)) x w + w := by
  have h := congrArg (fun T : E →L[ℝ] E => T w)
    (combination_hessian (cut_smooth R v) (quadratic_smooth 1) 1 1 x)
  have hg : gradient (quadratic 1 (0 : E)) = id := by funext z; simp [quadratic_gradient]
  unfold objective
  simpa only [one_mul,one_smul,hg,fderiv_id,add_apply,ContinuousLinearMap.id_apply] using h

lemma third_eq (R : ℝ) (v : Fin (m + 1) → E) (x : E) :
    fderiv ℝ (fderiv ℝ (gradient (objective R v))) x =
      fderiv ℝ (fderiv ℝ (gradient (cut R v))) x := by
  unfold objective
  simpa only [one_mul,one_smul,quadratic_third,add_zero] using
    combination_third (cut_smooth R v) (quadratic_smooth 1) 1 1 x

lemma inside (v : Fin (m + 1) → E) (x : E) (hx : ‖x‖ < R) :
    cut R v =ᶠ[𝓝 x] chain v := by
  have hr := lt_of_le_of_lt (norm_nonneg _) hx
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hx)] with y hy
  rw [cut, (RelativeHessianCutoffSpatial.inside_jets hr y (le_of_lt hy)).1, one_mul]

lemma outside (hv : Orthonormal ℝ v) (hR : 2 ^ 120 * (m + 1 : ℕ) ≤ R)
    (x : E) (hx : R ≤ ‖x‖) : R / 2 ≤ ‖gradient (objective R v) x‖ := by
  have hr := high_radius hR
  have hc := (RelativeHessianCutoffBounds.bounds (by linarith : 0 < R) x).1
  have hh : ‖gradient (cut R v) x‖ ≤ R / 2 := by
    unfold cut
    rw [ProductCompositionJets.product_gradient (RelativeHessianCutoffSpatial.smooth _)
      (BarrierSaddleChain.smooth _)]
    apply (norm_add_le _ _).trans
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ 1 * (2 ^ 68 * (m + 1 : ℕ)) + (1024 * (m + 1 : ℕ)) * (2 ^ 32 / R) :=
        add_le_add (mul_le_mul (cut_le R x) (chain_bounds hv x).1 (norm_nonneg _) (by norm_num))
          (mul_le_mul (value_bound v x) hc (norm_nonneg _) (by positivity))
      _ = 2 ^ 68 * (m + 1 : ℕ) + (1024 * 2 ^ 32) * ((m + 1 : ℕ) / R ^ 1) := by ring
      _ ≤ _ := by linarith [ratio hR 1 le_rfl]
  rw [gradient_eq]
  have ht := norm_sub_le (gradient (cut R v) x + x) (gradient (cut R v) x)
  rw [add_sub_cancel_left] at ht
  linarith

set_option maxHeartbeats 600000 in
lemma absolute (hv : Orthonormal ℝ v) (hR : 2 ^ 120 * (m + 1 : ℕ) ≤ R) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (objective R v))) x‖ ≤ 2 ^ 71 := by
  have hr := high_radius hR
  have hpos : 0 < R := by linarith
  obtain ⟨hg,hH,hT⟩ := chain_bounds hv x
  obtain ⟨hc,hc₂,hc₃⟩ := RelativeHessianCutoffBounds.bounds hpos x
  rw [third_eq]
  apply (ProductCompositionJets.product_third_norm (RelativeHessianCutoffSpatial.smooth R)
    (BarrierSaddleChain.smooth v) x).trans
  calc
    _ ≤ 1 * 2 ^ 70 + (1024 * (m + 1 : ℕ)) * (2 ^ 32 / R ^ 3) +
        3 * (2 ^ 32 / R) * (2 ^ 68 * (m + 1 : ℕ)) +
        3 * (2 ^ 68 * (m + 1 : ℕ)) * (2 ^ 32 / R ^ 2) := by
      gcongr <;> first | exact cut_le R x | exact value_bound v x
    _ = 2 ^ 70 + (1024 * 2 ^ 32) * ((m + 1 : ℕ) / R ^ 3) +
        (3 * 2 ^ 100) * ((m + 1 : ℕ) / R ^ 1) +
        (3 * 2 ^ 100) * ((m + 1 : ℕ) / R ^ 2) := by ring
    _ ≤ _ := by linarith [ratio hR 1 le_rfl, ratio hR 2 (by omega), ratio hR 3 (by omega)]

lemma relative (hv : Orthonormal ℝ v) (hR : 2 ^ 120 * (m + 1 : ℕ) ≤ R) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (gradient (objective R v))) x‖ ≤ 2 ^ 73 * ‖gradient (objective R v) x‖ := by
  by_cases h : ‖gradient (objective R v) x‖ < 1 / 4
  · have hx : ‖x‖ < R := by
      by_contra! hn
      linarith [outside hv hR x hn, high_radius hR]
    obtain ⟨_,hg,_,hT⟩ := local_jets_eq (inside v x hx)
    rw [gradient_eq,hg] at h
    rw [third_eq,hT,third_zero hv x h]
    have hz : ‖(0 : E →L[ℝ] E →L[ℝ] E)‖ = 0 := @norm_zero (E →L[ℝ] E →L[ℝ] E) _
    rw [hz]
    positivity
  · linarith [absolute hv hR x]

lemma saddle (hv : Orthonormal ℝ v) (x : E) (hx : ‖x‖ < R)
    (j : Fin (m + 1)) (hj : |⟪v j, x⟫| ≤ 5 / 2) :
    ∃ u, ‖u‖ = 1 ∧ ⟪u, fderiv ℝ (gradient (objective R v)) x u⟫ ≤ -1 := by
  obtain ⟨i,hi⟩ := negative hv x j hj
  refine ⟨v i, hv.norm_eq_one i, ?_⟩
  rw [hessian_eq, (local_jets_eq (inside v x hx)).2.2.1, inner_add_right,
    real_inner_self_eq_norm_sq, hv.norm_eq_one, real_inner_comm]
  linarith

end LongTails.Proofs.BarrierSaddleLocalization
