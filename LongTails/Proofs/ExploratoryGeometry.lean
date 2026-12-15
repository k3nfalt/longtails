import LongTails.Algorithms.ExploratoryAcceleration
import LongTails.Proofs.BFGSLogDet

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration

namespace LongTails.Proofs.ExploratoryAcceleration

variable {d : ℕ} {c : ℝ} (H : Geometry d c)

lemma unit_ne : {x | H.N x ≤ 1}.Nonempty := ⟨0, by simp⟩

lemma linear_cont (v : Vec d) : Continuous fun x => v ⬝ᵥ x := by
  simp only [dotProduct]
  fun_prop

lemma dual_peak (v : Vec d) :
    ∃ x, H.N x ≤ 1 ∧ v ⬝ᵥ x = dual H v ∧
      ∀ y, H.N y ≤ 1 → v ⬝ᵥ y ≤ v ⬝ᵥ x := by
  obtain ⟨x, hx, hm⟩ := H.compact.exists_isMaxOn (unit_ne H) (linear_cont v).continuousOn
  refine ⟨x, hx, ?_, fun y hy => hm hy⟩
  symm
  apply IsGreatest.csSup_eq
  exact ⟨⟨x, hx, rfl⟩, by rintro _ ⟨z, hz, rfl⟩; exact hm hz⟩

lemma dual_le_one (v x : Vec d) (hx : H.N x ≤ 1) : v ⬝ᵥ x ≤ dual H v := by
  obtain ⟨_, _, he, h⟩ := dual_peak H v
  exact (h x hx).trans_eq he

lemma dual_nn (v : Vec d) : 0 ≤ dual H v := by
  simpa using dual_le_one H v 0 (by simp)

lemma unit_scale (x : Vec d) (hx : H.N x ≠ 0) : H.N ((H.N x)⁻¹ • x) ≤ 1 := by
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (apply_nonneg _ _)),
    inv_mul_cancel₀ hx]

lemma dot_le_dual (v x : Vec d) : v ⬝ᵥ x ≤ dual H v * H.N x := by
  by_cases hx : H.N x = 0
  · rw [H.definite _ hx]; simp
  have h := dual_le_one H v _ (unit_scale H x hx)
  rw [dotProduct_smul, smul_eq_mul, inv_mul_le_iff₀
    (lt_of_le_of_ne (apply_nonneg H.N x) (Ne.symm hx)), mul_comm] at h
  exact h

lemma dual_abs (v x : Vec d) (hx : H.N x ≤ 1) : |v ⬝ᵥ x| ≤ dual H v := by
  refine abs_le.mpr ⟨?_, dual_le_one H v x hx⟩
  have h := dual_le_one H v (-x) (by simpa using hx)
  rw [dotProduct_neg] at h
  linarith

lemma dual_pos {v : Vec d} (hv : v ≠ 0) : 0 < dual H v := by
  have h := LongTails.Proofs.BFGSLogPotential.posDef_quad_pos PosDef.one hv
  rw [one_mulVec] at h
  by_contra! hn
  exact (not_lt_of_ge ((dot_le_dual H v v).trans
    (mul_nonpos_of_nonpos_of_nonneg hn (apply_nonneg H.N v)))) h

variable {p : Public} {W : ℝ} {m : Fin p.k → ℝ}

lemma beta_one (p : Public) (hk : 0 < p.k) : 1 ≤ β p :=
  le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hk))

lemma c_nn (i : Fin p.k) : 0 ≤ p.c i := by
  have h := ((p.H i).range 0 (by simp)).2
  rwa [(p.H i).origin] at h

lemma factor_sq (i : Fin p.k) : factor p i ^ 2 = β p + p.c i := by
  have h := beta_one p (Nat.pos_of_ne_zero (by have := i.isLt; omega))
  exact Real.sq_sqrt (by linarith [c_nn i])

lemma factor_pos (i : Fin p.k) : 0 < factor p i := by
  have h := beta_one p (by have := i.isLt; omega)
  exact Real.sqrt_pos.mpr (by linarith [c_nn i])

lemma reg_pos (hW : 0 < W) (i : Fin p.k) : 0 < reg p W i :=
  div_pos hW (sq_pos_of_pos (factor_pos i))

lemma radius_pos (hW : 0 < W) (hm : ∀ i, 0 < m i) (i : Fin p.k) :
    0 < radius p W m i := div_pos hW (mul_pos (factor_pos i) (hm i))

lemma arm_opt (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :
    (p.H i).N (arm p W m G i) ≤ 1 ∧
    ∀ y, (p.H i).N y ≤ 1 → score p W m G i y ≤ value p W m G i := by
  have hc : ContinuousOn (score p W m G i) {x | (p.H i).N x ≤ 1} :=
    (continuousOn_const.mul (linear_cont G).continuousOn).sub
      (continuousOn_const.mul (p.H i).cont)
  obtain ⟨x, hx, h⟩ := (p.H i).compact.exists_isMaxOn (unit_ne _) hc
  unfold value arm
  apply Classical.epsilon_spec (p := fun v => (p.H i).N v ≤ 1 ∧
    ∀ y, (p.H i).N y ≤ 1 → score p W m G i y ≤ score p W m G i v)
  exact ⟨x, hx, fun _ hy => h hy⟩

lemma value_nn (p : Public) (W : ℝ) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k) :
    0 ≤ value p W m G i := by
  simpa [score, (p.H i).origin] using (arm_opt p W m G i).2 0 (by simp)

lemma arm_gap (hW : 0 < W) (m : Fin p.k → ℝ) (G : Vec p.d) (i : Fin p.k)
    {y : Vec p.d} (hy : (p.H i).N y ≤ 1) :
    score p W m G i y + reg p W i * (p.H i).N (arm p W m G i - y) ^ 2 / 4 ≤
      value p W m G i := by
  let x := arm p W m G i
  obtain ⟨hx, hm⟩ := arm_opt p W m G i
  have h := (p.H i).strong x y hx hy (1 / 2) (by norm_num) (by norm_num)
  have hv := hm ((1 - 1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) (by
    apply (map_add_le_add _ _ _).trans
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    norm_num
    change (p.H i).N x ≤ 1 at hx
    linarith)
  change score p W m G i _ + reg p W i * (p.H i).N (x - y) ^ 2 / 4 ≤ score p W m G i x
  change score p W m G i _ ≤ score p W m G i x at hv
  simp only [score, dotProduct_add, dotProduct_smul, smul_eq_mul] at hv ⊢
  linarith [mul_le_mul_of_nonneg_left h (reg_pos hW i).le]

end LongTails.Proofs.ExploratoryAcceleration
