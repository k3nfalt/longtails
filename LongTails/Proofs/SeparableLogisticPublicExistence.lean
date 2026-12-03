import LongTails.Proofs.SeparableLogisticPublicGeometry

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate
open LongTails.Proofs.SeparableLogisticPublicGeometry

namespace LongTails.Proofs.SeparableLogisticPublicExistence

lemma score_update (p : Params) (η : ℝ) (w v : Point p) :
    ⟪w - η • gradient p w, v⟫ = ⟪w, v⟫ +
      (η / (p.n : ℝ)) * ∑ i, Real.sigmoid (-⟪w, signed p i⟫) * ⟪signed p i, v⟫ := by
  simp only [gradient, smul_neg, sub_neg_eq_add, inner_add_left, real_inner_smul_left,
    sum_inner, div_eq_mul_inv]
  ring

lemma scalar_work (x : ℝ) : Real.sigmoid (-x) * x ≤ 1 := by
  rw [Real.sigmoid_def, neg_neg, inv_mul_eq_div, div_le_iff₀ (by positivity)]
  linarith only [Real.add_one_le_exp x]

lemma inward (p : Params) (w : Point p) : -1 ≤ ⟪gradient p w,w⟫ := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  have hs : ∑ i : Fin p.n, Real.sigmoid (-⟪w,signed p i⟫)*⟪signed p i,w⟫ ≤ (p.n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin p.n, (1:ℝ) := Finset.sum_le_sum fun i _ => by
        rw [real_inner_comm (signed p i) w]
        exact scalar_work _
      _ = _ := by simp
  simp only [gradient, inner_neg_left, real_inner_smul_left, sum_inner]
  rw [← div_eq_inv_mul]
  linarith only [(div_le_one hn).mpr hs]

lemma norm_growth (p : Params) (k : ℕ) :
    ‖(next p 1)^[k] 0‖ ^ 2 ≤ k * (2 + rowBound p ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    let w : Point p := (next p 1)^[k] 0
    have hw := inward p w
    have hg := pow_le_pow_left₀ (norm_nonneg _) (norm_gradient_le p w) 2
    rw [Function.iterate_succ_apply', next, one_smul, norm_sub_sq_real, Nat.cast_succ]
    rw [real_inner_comm]
    change ‖w‖^2 ≤ _ at ih
    change ‖w‖^2 - 2*⟪gradient p w,w⟫ + ‖gradient p w‖^2 ≤ _
    linarith

lemma has_separator (p : Params) (hg : 0 < margin p) :
    ∃ u : Point p, ‖u‖ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ i, δ ≤ ⟪signed p i,u⟫ := by
  have : Nonempty {u : Point p // ‖u‖ = 1} := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  obtain ⟨u,hu⟩ := exists_lt_of_lt_ciSup hg
  refine ⟨u.val,u.property,_,hu,fun i => ?_⟩
  rw [real_inner_comm]
  exact ciInf_le (Set.finite_range _).bddBelow i

lemma significant (p : Params) (hε : 0 < p.ε) (w : Point p) (hm : p.ε < loss p w) :
    ∃ i, Real.sigmoid (Real.log p.ε) ≤ Real.sigmoid (-⟪w,signed p i⟫) := by
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  by_contra! h
  have hu (i : Fin p.n) : Real.log (1+Real.exp (-⟪w,signed p i⟫)) ≤ p.ε := by
    have hi := Real.sigmoid_lt_iff.mp (h i)
    have he := Real.exp_lt_exp.mpr hi
    rw [Real.exp_log hε] at he
    linarith only [he,Real.log_le_sub_one_of_pos (show 0 < 1+Real.exp (-⟪w,signed p i⟫) by positivity)]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin p.n))) => hu i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  exact (not_le.mpr hm) ((div_le_iff₀ hn).mpr (by linarith only [hs]))

lemma unit_step_hits (p : Params) (hε : 0 < p.ε) (hg : 0 < margin p) :
    ∃ k : ℕ, loss p ((next p 1)^[k] 0) ≤ p.ε := by
  classical
  obtain ⟨u,hu,δ,hδ,hsep⟩ := has_separator p hg
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast p.n.pos
  let d := Real.sigmoid (Real.log p.ε)*δ/(p.n : ℝ)
  have hd : 0 < d := div_pos (mul_pos (Real.sigmoid_pos _) hδ) hn
  by_contra! hall
  have hproj (k : ℕ) : (k : ℝ)*d ≤ ⟪(next p 1)^[k] 0,u⟫ := by
    induction k with
    | zero => simp
    | succ k ih =>
      let w : Point p := (next p 1)^[k] 0
      obtain ⟨i,hi⟩ := significant p hε w (hall k)
      have hsum : Real.sigmoid (Real.log p.ε)*δ ≤
          ∑ j, Real.sigmoid (-⟪w,signed p j⟫)*⟪signed p j,u⟫ := by
        refine (mul_le_mul hi (hsep i) hδ.le (Real.sigmoid_nonneg _)).trans ?_
        exact Finset.single_le_sum
          (fun j _ => mul_nonneg (Real.sigmoid_nonneg (-⟪w,signed p j⟫)) (hδ.le.trans (hsep j))) (Finset.mem_univ i)
      rw [Function.iterate_succ_apply',next,score_update,
        one_div, ← div_eq_inv_mul, Nat.cast_succ,add_mul,one_mul]
      exact add_le_add ih (div_le_div_of_nonneg_right hsum hn.le)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((2+rowBound p^2)/d^2))
  have hk' : 0 < (k : ℝ) := lt_trans zero_lt_one ((le_max_left _ _).trans_lt hk)
  have a := (hproj k).trans (real_inner_le_norm _ _)
  rw [hu,mul_one] at a
  have ha := (pow_le_pow_left₀ (mul_nonneg hk'.le hd.le) a 2).trans (norm_growth p k)
  have hb := (div_lt_iff₀ (sq_pos_of_pos hd)).mp ((le_max_right _ _).trans_lt hk)
  nlinarith only [ha,mul_lt_mul_of_pos_left hb hk']

end LongTails.Proofs.SeparableLogisticPublicExistence
