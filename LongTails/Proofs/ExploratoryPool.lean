import LongTails.Proofs.ExploratoryGeometry

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration

namespace LongTails.Proofs.ExploratoryAcceleration

variable {p : Public} {W : ℝ} {m : Fin p.k → ℝ}

noncomputable def pool (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) :=
  temp p W * Real.log (∑ i, raw p W m G i)

lemma temp_pos (hk : 0 < p.k) (hW : 0 < W) : 0 < temp p W :=
  div_pos hW (lt_of_lt_of_le zero_lt_one (beta_one p hk))

lemma total_pos (hk : 0 < p.k) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) :
    0 < ∑ i, raw p W m G i := by
  let i : Fin p.k := ⟨0, hk⟩
  exact (Real.exp_pos _).trans_le (Finset.single_le_sum (f := raw p W m G)
    (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ i))

lemma prob_pos (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :
    0 < prob p W m G i :=
  div_pos (Real.exp_pos _) (total_pos (by have := i.isLt; omega) _ _ _)

lemma prob_sum (hk : 0 < p.k) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) :
    ∑ i, prob p W m G i = 1 := by
  simp only [prob, ← Finset.sum_div, div_self (total_pos hk W m G).ne']

lemma prob_log (hW : 0 < W) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :
    temp p W * Real.log (prob p W m G i) = value p W m G i - pool p W m G := by
  have hk : 0 < p.k := by have := i.isLt; omega
  rw [prob, Real.log_div (show raw p W m G i ≠ 0 from (Real.exp_pos _).ne')
    (total_pos hk _ _ _).ne',
    mul_sub, raw, Real.log_exp, mul_div_cancel₀ _ (temp_pos hk hW).ne']
  rfl

lemma value_le (hW : 0 < W) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :
    value p W m G i ≤ pool p W m G := by
  have hk : 0 < p.k := by have := i.isLt; omega
  have h : prob p W m G i ≤ 1 :=
    (Finset.single_le_sum (f := prob p W m G) (fun _ _ => (prob_pos _ _ _ _).le)
      (Finset.mem_univ i)).trans_eq (prob_sum hk _ _ _)
  exact sub_nonpos.mp ((prob_log hW m G i).symm.trans_le
    (mul_nonpos_of_nonneg_of_nonpos (temp_pos hk hW).le
      (Real.log_nonpos (prob_pos _ _ _ _).le h)))

lemma pool_initial (hk : 0 < p.k) (hW : 0 < W) (m : Fin p.k → ℝ) :
    pool p W m 0 ≤ W := by
  have hv (i : Fin p.k) : value p W m 0 i = 0 := by
    refine le_antisymm ?_ (value_nn _ _ _ _ _)
    rw [value, score, zero_dotProduct, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg (reg_pos hW _).le
      ((p.H i).range _ (arm_opt _ _ _ _ _).1).1)
  simp only [pool, raw, hv, zero_div, Real.exp_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hb : 0 < β p := zero_lt_one.trans_le (beta_one _ hk)
  rw [temp, div_mul_eq_mul_div, div_le_iff₀ hb]
  unfold β
  linarith

lemma pool_lower (hk : 0 < p.k) (hW : 0 < W) (m : Fin p.k → ℝ) (G : Vec p.d) :
    pool p W m 0 ≤ pool p W m G := by
  apply mul_le_mul_of_nonneg_left _ (temp_pos hk hW).le
  apply Real.log_le_log (total_pos hk _ _ _)
  refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right ?_ (temp_pos hk hW).le)
  refine le_trans ?_ (value_nn _ _ _ _ _)
  rw [value, score, zero_dotProduct, mul_zero, zero_sub]
  exact neg_nonpos.mpr (mul_nonneg (reg_pos hW _).le
    ((p.H i).range _ (arm_opt _ _ _ _ _).1).1)

lemma pool_shrink (hk : 0 < p.k) (hW : 0 < W) (hm : ∀ i, 0 < m i)
    {n : Fin p.k → ℝ} (hn : ∀ i, m i ≤ n i) (G : Vec p.d) :
    pool p W n G ≤ pool p W m G := by
  apply mul_le_mul_of_nonneg_left _ (temp_pos hk hW).le
  apply Real.log_le_log (total_pos hk _ _ _)
  refine Finset.sum_le_sum fun i _ => Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right ?_ (temp_pos hk hW).le)
  have hr : radius p W n i ≤ radius p W m i :=
    div_le_div_of_nonneg_left hW.le (mul_pos (factor_pos i) (hm i))
      (mul_le_mul_of_nonneg_left (hn i) (factor_pos i).le)
  have h := value_nn p W n G i
  have h1 := mul_nonneg (reg_pos hW i).le ((p.H i).range _ (arm_opt p W n G i).1).1
  have h2 : 0 ≤ G ⬝ᵥ arm p W n G i := by
    apply nonneg_of_mul_nonneg_right _ (radius_pos hW (fun j => (hm j).trans_le (hn j)) i)
    unfold value score at h
    linarith
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_right hr h2) _).trans
    ((arm_opt p W m G i).2 _ (arm_opt p W n G i).1)

lemma pool_support (hW : 0 < W) (hm : ∀ i, 0 < m i) (G : Vec p.d) (i : Fin p.k)
    (x : Vec p.d) :
    W * (G ⬝ᵥ x) ≤ factor p i * m i * (p.H i).N x * (pool p W m G + W) := by
  have hv := (arm_opt p W m G i).2
  have h := value_le hW m G i
  have hu : radius p W m i * dual (p.H i) G ≤ pool p W m G + W := by
    obtain ⟨v, hN, he, _⟩ := dual_peak (p.H i) G
    have ha := hv v hN
    rw [score, he] at ha
    have hb : reg p W i * (p.H i).ψ v ≤ W := by
      rw [reg, div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos (factor_pos i))]
      apply mul_le_mul_of_nonneg_left _ hW.le
      rw [factor_sq]
      linarith [beta_one p (by have := i.isLt; omega), ((p.H i).range _ hN).2]
    linarith
  rw [radius, div_mul_eq_mul_div, div_le_iff₀ (mul_pos (factor_pos i) (hm i))] at hu
  linarith [mul_le_mul_of_nonneg_right hu (apply_nonneg (p.H i).N x),
    mul_le_mul_of_nonneg_left (dot_le_dual (p.H i) G x) hW.le]

end LongTails.Proofs.ExploratoryAcceleration
