import LongTails.Proofs.MarkovOmissionBasis

open scoped RealInnerProductSpace

namespace LongTails.Proofs.MarkovOmission

open AbcHardFunction AbcHardSimulation AbcHardGeometry AbcChain

variable {d M D n s : ℕ} (A : Layout d (n+1) M D) (w : Word (n+1) M D)

noncomputable def project (x : Space d) := sel A.anchor ((rotation A w).symm x)

noncomputable def force (x : Space d) :=
  rotation A w (hardGrad A.anchor ((rotation A w).symm x))

lemma project_eq (hM : 0 < M) (x : Space d) (i : Fin (n+1)) :
    project A w x i = ⟪direction A w i,x⟫ := by
  rw [project, sel_apply, ← axis_dot, ← rotation_axis A w hM,
    LinearIsometryEquiv.inner_map_eq_flip]

lemma force_large (x : Space d) (h : |project A w x (Fin.last n)| < 1) :
    1/20 ≤ ‖force A w x‖ := by
  rw [force, LinearIsometryEquiv.norm_map]
  exact hardGrad_lower _ _ h

lemma force_outside (x : Space d) (h : 2 * radius n ≤ ‖x‖) :
    force A w x = wallGrad n x := by
  rw [force, hardGrad_outside _ _ (by simpa using h), wallGrad, map_smul,
    LinearIsometryEquiv.apply_symm_apply, wallGrad]

lemma force_bound (x : Space d) (h : ‖x‖ ≤ 2 * radius n) :
    ‖force A w x‖ ≤ 32 * (n+1 : ℝ) := by
  let y := (rotation A w).symm x
  let t := SmoothConvexFiniteGeometry.weight (width n) (chain (sel A.anchor y)) (wallFn n y)
  have ht : 0 ≤ t := SmoothConvexFiniteGeometry.weight_nonneg _ _ _
  have ht' : t ≤ 1 := SmoothConvexFiniteGeometry.weight_le_one _ _ _
  have hw : ‖wallGrad n y‖ ≤ 4 := by
    rw [wallGrad_norm, div_le_iff₀ (radius_pos n)]
    dsimp [y]
    rw [LinearIsometryEquiv.norm_map]
    linarith
  rw [force, LinearIsometryEquiv.norm_map, hardGrad]
  apply (norm_add_le _ _).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg (sub_nonneg.mpr ht')]
  have hf := (adjoint_norm A.anchor _).trans (field_norm (sel A.anchor y))
  have hf' := hf.trans (mul_le_mul_of_nonneg_left (sqrt_bounds n).2 (by norm_num))
  apply (add_le_add (mul_le_of_le_one_left (norm_nonneg _) ht')
    (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 ht))).trans
  apply (add_le_add hf' hw).trans
  linarith [Nat.cast_nonneg (α := ℝ) n]

lemma force_change (hM : 0 < M) (z : Fin s → Fin M) (c : Fin D) (x : Space d)
    (h : ‖x‖ ≤ 2 * radius n) :
    ‖force A w x - force A (eraseSlots w z c) x‖ ≤
      (n+1 : ℕ) * (4 * ((Real.sqrt M)⁻¹ * (s * 2)) *
        (32 * (n+1 : ℝ) + 1024 * (2 * radius n))) := by
  let U := rotation A w
  let V := rotation A (eraseSlots w z c)
  let g := hardGrad A.anchor
  let a := g (U.symm x)
  let b := g (V.symm x)
  let C : ℝ := (n+1 : ℕ) * (4 * ((Real.sqrt M)⁻¹ * (s * 2)))
  have step (y : Space d) : ‖U y - V y‖ ≤ C * ‖y‖ := by
    rw [show C * ‖y‖ = (n+1 : ℕ) * (4 * ((Real.sqrt M)⁻¹ * (s * 2)) * ‖y‖) by
      dsimp [C]; ring]
    exact rotation_change A w hM z c y
  have ha : ‖a‖ ≤ 32 * (n+1 : ℝ) := by
    rw [← U.norm_map a]
    exact force_bound A w x h
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : ‖U.symm x - V.symm x‖ ≤ C * (2 * radius n) := by
    have h1 := step (U.symm x)
    rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] at h1
    rw [← V.norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply, norm_sub_rev]
    exact h1.trans (mul_le_mul_of_nonneg_left h hc)
  change ‖U a - V b‖ ≤ _
  apply (norm_sub_le_norm_sub_add_norm_sub _ (V a) _).trans
  rw [← map_sub, LinearIsometryEquiv.norm_map]
  have h1 := (step a).trans (mul_le_mul_of_nonneg_left ha hc)
  have h2 := (hardGrad_lipschitz A.anchor (U.symm x) (V.symm x)).trans
    (mul_le_mul_of_nonneg_left hd (by norm_num))
  apply (add_le_add h1 h2).trans
  dsimp [C]
  exact le_of_eq (by ring)

open AbcChainMask SmoothConvexFiniteGeometry

lemma force_trunc (x : Space d) (r : ℕ)
    (hs : ∀ i : Fin (n+1), r ≤ i.val → |project A w x i| ≤ 1/4) :
    let t := weight (width n) (chain (trunc (r+1) (project A w x))) (wallFn n x)
    force A w x =
      t • rotation A w ((sel A.anchor).adjoint (visibleField (r+1) (project A w x))) +
      (1-t) • wallGrad n x := by
  dsimp only [force, project]
  rw [← visibleGrad_eq A.anchor r _ hs, visibleGrad, map_add, map_smul, map_smul]
  simp only [wallFn, wallGrad, LinearIsometryEquiv.norm_map, map_smul,
    LinearIsometryEquiv.apply_symm_apply]

lemma force_prefix (hM : 0 < M) (v : Word (n+1) M D) (x : Space d) (r : ℕ)
    (he : ∀ i : Fin (n+1), i.val ≤ r → ∀ a, w (i,a) = v (i,a))
    (hw : ∀ i : Fin (n+1), r ≤ i.val → |project A w x i| ≤ 1/4)
    (hv : ∀ i : Fin (n+1), r ≤ i.val → |project A v x i| ≤ 1/4) :
    force A w x = force A v x := by
  have hp (y : Space d) (i : Fin (n+1)) (hi : i.val < r+1) :
      project A w y i = project A v y i := by
    rw [project_eq A w hM, project_eq A v hM, dot_direction, dot_direction]
    simp only [he i (by omega)]
  let b := visibleField (r+1) (project A v x)
  have hb : rotation A w ((sel A.anchor).adjoint b) =
      rotation A v ((sel A.anchor).adjoint b) := by
    ext j
    rw [← axis_dot, ← axis_dot j (rotation A v _), real_inner_comm,
      real_inner_comm (rotation A v _), LinearIsometryEquiv.inner_map_eq_flip,
      LinearIsometryEquiv.inner_map_eq_flip, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left]
    change ⟪b, project A w (axis j)⟫ = ⟪b, project A v (axis j)⟫
    rw [PiLp.inner_apply, PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i.val < r+1
    · rw [hp _ i hi]
    · have hz : b i = 0 := by simp only [b, visibleField]; rw [ite_eq_right hi]
      rw [hz, inner_zero_left, inner_zero_left]
  rw [force_trunc A w x r hw, force_trunc A v x r hv]
  simp only [trunc_congr (r+1) _ _ (hp x), visibleField_congr (r+1) _ _ (hp x)]
  unfold b at hb
  rw [hb]

end LongTails.Proofs.MarkovOmission
