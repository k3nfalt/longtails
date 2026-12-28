import LongTails.Proofs.RelativeBitsChannels

open InnerProductSpace
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeBitsGate

open RelativeBitsChannels RelativeBitsGeometry RelativeBitsCounting RelativeBitsMask
open BitBudgetJets BitBudgetJets.J2 BitBudgetHard BitBudgetLeaves
open BitBudgetInstance BitBudgetStationarity BitBudgetLowerBound EllSmoothProfiles

variable {d : ℕ} (X : Block d) (w : Signs X)

noncomputable def score (x : Space d) :=
  qv (blockSet (layout d) (X.T - 1)) ((dataOf X w).u (X.T - 1)) (coords X.s X.start x)

noncomputable def gate (x : Space d) := 1 - psi (2 * score X w x)

noncomputable def gateJ (x δ : Space d) :=
  (const 1).sub (phiJ (qj (layout d) (dataOf X w) (X.T - 1)
    (coords X.s X.start x) (coords X.s 0 δ)))

lemma gate_jet : JetFn (gate X w) (gateJ X w) where
  diff := by
    unfold gate score
    refine (differentiable_const (1 : ℝ)).sub (fun x => ?_)
    exact DifferentiableAt.comp (g := psi) (f := fun y => 2 * score X w y) x
      (psi_hasDerivAt _).differentiableAt ((d_qv X.s X.start _ _ x).const_mul 2)
  valid x δ := by
    simp only [gateJ, coords_line]
    exact (valid_const 1).sub (phiJ_valid (qj_valid _ _ _ _ _))
  val x δ := by
    change 1 - psi (2 * (qJ _ _ _ _).v) = _
    rw [qJ_v]
    rfl

lemma fixed (x : Space d) (b : ℝ) (h : ∀ δ, gateJ X w x δ = const b) :
    gate X w x = b ∧ gradient (gate X w) x = 0 := by
  refine ⟨by rw [← (gate_jet X w).val x 0, h]; rfl, ?_⟩
  apply ext_inner_right ℝ
  intro δ
  rw [← (gate_jet X w).d_eq, h, inner_zero_left]
  rfl

lemma closed (x : Space d) (h : score X w x ≤ 1 / 8) :
    gate X w x = 1 ∧ gradient (gate X w) x = 0 := by
  apply fixed
  intro δ
  unfold gateJ qj
  rw [phiJ_of_le (by rw [qJ_v]; exact h.trans (by norm_num))]
  ext <;> norm_num [J2.sub, const]

lemma opened (x : Space d) (h : 1 / 2 ≤ score X w x) :
    gate X w x = 0 ∧ gradient (gate X w) x = 0 := by
  apply fixed
  intro δ
  unfold gateJ qj
  rw [phiJ_of_ge (by rw [qJ_v]; exact h)]
  ext <;> norm_num [J2.sub, const]

lemma gate_bounds (hs : 0 < X.s) (x δ : Space d) :
    |gate X w x| ≤ 1 ∧ |(gateJ X w x δ).d| ≤ 50 * (X.s⁻¹ * ‖δ‖) ∧
      |(gateJ X w x δ).s| ≤ 636 * (X.s⁻¹ * ‖δ‖) ^ 2 := by
  let S := blockSet (layout d) (X.T - 1)
  let v := coords X.s 0 δ
  have hu : nsq S v ≤ (X.s⁻¹ * ‖δ‖) ^ 2 := by
    rw [mul_pow, ← nsq_coords]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  obtain ⟨_, hd, ht⟩ := qj_bounds (inst_ok (layout d) X.T w) (X.T - 1) (coords X.s X.start x) v
  obtain ⟨h0, h1, h2, h3⟩ := phiJ_ok hd ht
  rw [Real.sq_sqrt (nsq_nonneg _ _)] at h2 h3
  let z := phiJ (qj (layout d) (dataOf X w) (X.T - 1) (coords X.s X.start x) v)
  rw [← (gate_jet X w).val x δ]
  change |1 - z.v| ≤ 1 ∧ |0 - z.d| ≤ _ ∧ |0 - z.s| ≤ _
  change 0 ≤ z.v at h0
  change z.v ≤ 1 at h1
  change z.d ^ 2 ≤ 2400 * (1 - z.v) * nsq S v at h2
  change |z.s| ≤ 636 * nsq S v at h3
  simp only [zero_sub, abs_neg]
  refine ⟨abs_le.mpr (by constructor <;> linarith), ?_, by linarith⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [h2, hu, mul_nonneg h0 (nsq_nonneg S v), nsq_nonneg S v]

lemma grad_bound {f : Space d → ℝ} {J : Space d → Space d → J2} (h : JetFn f J)
    (x : Space d) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ δ, |(J x δ).d| ≤ C * ‖δ‖) :
    ‖gradient f x‖ ≤ C := by
  by_cases hz : ‖gradient f x‖ = 0
  · rwa [hz]
  have e := hd (gradient f x)
  rw [h.d_eq, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _), sq] at e
  exact le_of_mul_le_mul_right e (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

noncomputable def residual (x : Space d) :=
  obj X (dataOf X w) x - certFn X (dataOf X w) x

noncomputable def residualJ (x δ : Space d) :=
  (hardJ (layout d) X.T (dataOf X w) X.a X.s X.start x δ).sub
    (centerJ (layout d) X.T (dataOf X w) X.a X.s X.start x δ)

lemma residual_jet : JetFn (residual X w) (residualJ X w) where
  diff := (diff X _).sub (center_jet _ _ _ _ _ _).diff
  valid x δ := ((hard_jet _ _ _ _ _ _).valid x δ).sub ((center_jet _ _ _ _ _ _).valid x δ)
  val x δ := by
    unfold residualJ residual obj certFn
    simp only [J2.sub, (hard_jet _ _ _ _ _ _).val, (center_jet _ _ _ _ _ _).val]

lemma residual_grad (x : Space d) :
    gradient (residual X w) x = gradient (obj X (dataOf X w)) x -
      gradient (certFn X (dataOf X w)) x := by
  apply ext_inner_right ℝ
  intro δ
  rw [← (residual_jet X w).d_eq, inner_sub_left]
  unfold obj certFn
  rw [← (hard_jet _ _ _ _ _ _).d_eq, ← (center_jet _ _ _ _ _ _).d_eq]
  rfl

lemma residual_bounds (ha : 0 < X.a) (hs : 0 < X.s) (x δ : Space d) :
    |residual X w x| ≤ 67 * X.a ∧
    |(residualJ X w x δ).d| ≤ 10000 * X.a * (X.s⁻¹ * ‖δ‖) ∧
    |(residualJ X w x δ).s| ≤ 2 ^ 39 * X.a * (X.s⁻¹ * ‖δ‖) ^ 2 := by
  rw [← (residual_jet X w).val x δ]
  exact bounds _ _ _ _ _ _ _ (inst_ok (layout d) _ w) ha hs δ

end LongTails.Proofs.RelativeBitsGate
