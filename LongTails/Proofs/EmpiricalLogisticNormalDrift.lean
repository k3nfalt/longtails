import LongTails.Proofs.EmpiricalLogisticLocalDescent

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Setups.EmpiricalLogisticExcessGD (optimum excess)
open LongTails.Proofs.SeparableLogisticExecution (step stoppedStep)

open LongTails.Setups.EmpiricalLogisticExcessGDLower (Rows dataset logistic risk Certificate Compatible envelope)

namespace LongTails.Proofs.EmpiricalLogisticExcess

lemma logistic_shift (x d : ℝ) : logistic x - |d| ≤ logistic (x + d) := by
  have hh := SeparableLogisticComparator.softplus_tangent x (x+d)
  have hb := mul_le_mul (le_abs_self d) (Real.sigmoid_le_one (-x))
    (Real.sigmoid_nonneg _) (abs_nonneg d)
  dsimp only [logistic]
  linarith only [hh, hb]

lemma normal_speed {p : Params} (y : Rows p) (u w : Point p) {A : ℝ}
    (ha : ∀ i, |⟪u, y i⟫| ≤ A) : |⟪u, gradient (dataset y) w⟫| ≤ A := by
  have hi (i : Fin p.n) : |Real.sigmoid (-⟪w, y i⟫) * ⟪u, y i⟫| ≤ A := by
    rw [abs_mul, abs_of_nonneg (Real.sigmoid_nonneg _)]
    simpa using mul_le_mul (Real.sigmoid_le_one _) (ha i) (abs_nonneg _) zero_le_one
  have h := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i))
  rw [gradient, inner_neg_right, real_inner_smul_right, inner_sum, abs_neg, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (npos p).le), ← div_eq_inv_mul, div_le_iff₀ (npos p)]
  simpa [real_inner_smul_right, mul_comm A] using h

lemma normal_motion {p : Params} (y : Rows p) (u : Point p) {A η : ℝ}
    (ha : ∀ i, |⟪u, y i⟫| ≤ A) (hη : 0 ≤ η) (j : ℕ) :
    |⟪u, (stoppedStep (dataset y) η)^[j] 0⟫| ≤ j * η * A := by
  have hA : 0 ≤ A := (abs_nonneg _).trans (ha 0)
  induction j with
  | zero => simp
  | succ j ih =>
    let w := (stoppedStep (dataset y) η)^[j] 0
    rw [Function.iterate_succ_apply', stoppedStep, Nat.cast_succ]
    split
    · nlinarith only [ih, mul_nonneg hη hA]
    · change |⟪u, w - η • gradient (dataset y) w⟫| ≤ _
      rw [inner_sub_right, real_inner_smul_right]
      calc
        _ ≤ |⟪u, w⟫| + |η * ⟪u, gradient (dataset y) w⟫| := abs_sub _ _
        _ ≤ j * η * A + η * A := by
          rw [abs_mul, abs_of_nonneg hη]
          exact add_le_add ih (mul_le_mul_of_nonneg_left (normal_speed _ _ _ ha) hη)
        _ = _ := by ring

lemma rank_one_delay {p : Params} (z : Rows p) (s : Fin p.n → ℝ) (u : Point p)
    (hu : ‖u‖ = 1) (hz : ∀ i, ⟪u, z i⟫ = 0) {k t η : ℝ}
    (hk : 0 < k) (ht : 0 < t) (hη : 0 ≤ η) (j : ℕ) :
    let y : Rows p := fun i => k • (z i + t • s i • u)
    let A := k * t * ‖s‖
    optimum (dataset z) - risk (p := p) s - j * η * A^2 ≤
      excess (dataset y) ((stoppedStep (dataset y) η)^[j] 0) := by
  let y : Rows p := fun i => k • (z i + t • s i • u)
  let w := (stoppedStep (dataset y) η)^[j] 0
  let A := k*t*‖s‖
  have ha : 0 ≤ A := by dsimp [A]; positivity
  have hi (i : Fin p.n) : |s i| ≤ ‖s‖ := norm_le_pi_norm s i
  have ip (i) : ⟪u, y i⟫ = k*t*s i := by
    simp [y, real_inner_smul_right, inner_add_right, hz, hu, mul_assoc]
  have hm : |⟪u, w⟫| ≤ j*η*A := normal_motion y u (fun i => by
    rw [ip, abs_mul, abs_of_pos (mul_pos hk ht)]
    exact mul_le_mul_of_nonneg_left (hi i) (mul_pos hk ht).le) hη j
  have hv (i) : ⟪(k*t)⁻¹ • u, signed (dataset y) i⟫ = s i := by
    rw [signed_dataset, real_inner_smul_left, ip]
    field_simp
  have hv' : optimum (dataset y) ≤ risk (p := p) s := by
    simpa only [loss_eq_risk, hv] using optimum_le (dataset y) ((k*t)⁻¹ • u)
  have hrow (i) : logistic ⟪k • w, z i⟫ - j*η*A^2 ≤ logistic ⟪w, y i⟫ := by
    let d := k*t*s i*⟪u, w⟫
    have h : |d| ≤ j*η*A^2 := by
      have hs : |k*t*s i| ≤ A := by
        rw [abs_mul, abs_of_pos (mul_pos hk ht)]
        exact mul_le_mul_of_nonneg_left (hi i) (mul_pos hk ht).le
      calc
        _ = |k*t*s i| * |⟪u, w⟫| := abs_mul _ _
        _ ≤ A * (j*η*A) := mul_le_mul hs hm (abs_nonneg _) ha
        _ = _ := by ring
    have hx : ⟪w, y i⟫ = ⟪k • w, z i⟫ + d := by
      simp only [y, real_inner_smul_right, inner_add_right, real_inner_smul_left, d,
        real_inner_comm w u]
      ring
    rw [hx]
    linarith only [logistic_shift ⟪k • w, z i⟫ d, h]
  have hl : loss (dataset z) (k • w) - j*η*A^2 ≤ loss (dataset y) w := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hrow i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at h
    simp only [loss_eq_risk, risk, signed_dataset]
    rw [sub_le_iff_le_add, div_le_iff₀ (npos p), add_mul, div_mul_cancel₀ _ (npos p).ne']
    linarith only [h, mul_comm (p.n : ℝ) (j * η * A^2)]
  change optimum (dataset z) - risk (p := p) s - j*η*A^2 ≤ loss (dataset y) w - optimum (dataset y)
  linarith only [optimum_le (dataset z) (k • w), hv', hl]

lemma rank_one_succeeds {p : Params} (z : Rows p) (s a : Fin p.n → ℝ) (u : Point p)
    (hu : ‖u‖ = 1) (hz : ∀ i, ⟪u, z i⟫ = 0) (ha : Certificate z a)
    (hs : ∑ i, a i * s i = 0) {k t η : ℝ} (hk : 0 < k) (ht : 0 < t)
    (hη : 0 < η) (hscale : η * p.R^2 ≤ 1/8) (hR : 0 < p.R) (T : ℕ) :
    let y : Rows p := fun i => k • (z i + t • s i • u)
    radius (dataset y) = p.R → margin (dataset y) = p.γ →
    1 ≤ (T:ℝ)*(2*η)*(k*t)^2*(p.ε - (risk (p := p) s - envelope z)) →
    excess (dataset y) ((stoppedStep (dataset y) η)^[T] 0) ≤ p.ε := by
  intro y hr hm hK
  let D : Instance p := ⟨dataset y, hm, hr⟩
  let v := (k*t)⁻¹ • u
  have htest : loss D.val v = risk (p := p) s := by
    rw [loss_eq_risk]
    apply congrArg (risk (p := p))
    funext i
    change ⟪(k*t)⁻¹ • u, k • (z i + t • s i • u)⟫ = _
    simp only [real_inner_smul_left, real_inner_smul_right, inner_add_right, hz,
      real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    field_simp
    ring
  have hl : envelope z ≤ optimum D.val := by
    apply le_ciInf
    intro w
    rw [loss_eq_risk]
    apply envelope_le
    refine ⟨a, ha, ?_⟩
    have hy : ∑ i, a i • y i = 0 := by
      simp only [y, smul_comm (a _) k, ← Finset.smul_sum, smul_add, Finset.sum_add_distrib,
        ha.2.2]
      rw [show (∑ i, a i • t • s i • u) = t • ((∑ i, a i * s i) • u) by
        simp only [Finset.sum_smul, ← Finset.smul_sum, smul_comm (a _) t, mul_smul]]
      simp [hs]
    change ∑ i, a i * ⟪w, signed (dataset y) i⟫ ≤ 0
    simpa [inner_sum, real_inner_smul_right] using
      (show ⟪w, ∑ i, a i • y i⟫ ≤ 0 by simp [hy])
  change excess D.val ((stoppedStep D.val η)^[T] 0) ≤ p.ε
  rcases stopped_or_raw D.val η T with hit | eq
  · dsimp only [excess]
    linarith only [hit, optimum_nonneg D.val]
  rw [eq]
  have hn : 0 < (T:ℝ) := by
    have hh : T ≠ 0 := by rintro rfl; norm_num at hK
    exact_mod_cast Nat.pos_of_ne_zero hh
  have hv : ‖v‖^2 = ((k*t)^2)⁻¹ := by
    simp [v, norm_smul, abs_of_pos hk, abs_of_pos ht, hu]
    field_simp
  have hc := stable_comparison D hR hη hscale v T
  rw [htest, hv] at hc
  have h1 : (T:ℝ)*(2*η)*(loss D.val ((step D.val η)^[T] 0) - risk (p := p) s)*(k*t)^2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_eq
      (inv_mul_cancel₀ (sq_pos_of_pos (mul_pos hk ht)).ne')
  by_contra! hf
  change p.ε < loss D.val ((step D.val η)^[T] 0) - optimum D.val at hf
  have h2 : p.ε - (risk (p := p) s - envelope z) <
      loss D.val ((step D.val η)^[T] 0) - risk (p := p) s := by linarith only [hl, hf]
  have h3 := mul_lt_mul_of_pos_left h2 (by positivity : 0 < (T:ℝ)*(2*η)*(k*t)^2)
  linarith only [h3, hK, h1, mul_right_comm ((T:ℝ)*(2*η))
    (loss D.val ((step D.val η)^[T] 0) - risk (p := p) s) ((k*t)^2)]

end LongTails.Proofs.EmpiricalLogisticExcess
