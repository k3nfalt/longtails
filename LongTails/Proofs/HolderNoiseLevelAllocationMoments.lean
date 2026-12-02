import LongTails.Proofs.CenteredDyadicDescent
import LongTails.Algorithms.HolderNoiseLevelAllocation

open MeasureTheory ProbabilityTheory

namespace OracleTemplate.LevelAllocation

open DyadicHolder

variable {E Ω : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace Ω]
  {p : Measure Ω} [IsProbabilityMeasure p] {F : E → ℝ} {g : E → Ω → E} {L M ν σ : ℝ}

local notation "P" => Measure.infinitePi fun _ : ℕ => p

omit [BorelSpace E] [SecondCountableTopology E] [IsProbabilityMeasure p] in
private lemma increment (H : CenteredDyadic.Hyp p F g L M ν σ) (η : ℝ) (j : ℕ) (x y : E)
    (hd : ‖x-y‖ ≤ 2^j * η) :
    ∫ ω, ‖(g x ω - g y ω) - (gradient F x - gradient F y)‖^2 ∂p ≤ variance η M ν σ j := by
  apply le_min
  · exact (H.msh x y).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (norm_nonneg _) hd (by linarith [H.ν_pos])) H.M_nn)
  · let e := fun x ω => g x ω - gradient F x
    have hm := integral_mono (H.diff_int x y)
      (((H.var_int x).const_mul 2).add ((H.var_int y).const_mul 2)) (fun ω => by
        change ‖(g x ω - g y ω) - (gradient F x - gradient F y)‖^2 ≤
          2 * ‖e x ω‖^2 + 2 * ‖e y ω‖^2
        rw [show (g x ω - g y ω) - (gradient F x - gradient F y) = e x ω - e y ω by dsimp [e]; abel]
        have h := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (e x ω) (e y ω)) 2
        nlinarith [h, sq_nonneg (‖e x ω‖ - ‖e y ω‖)])
    simp only [Pi.add_apply] at hm
    rw [integral_add ((H.var_int x).const_mul 2) ((H.var_int y).const_mul 2),
      integral_const_mul, integral_const_mul] at hm
    linarith [H.var x, H.var y]

lemma error_moment (H : CenteredDyadic.Hyp p F g L M ν σ) (cfg : DyadicConfig) (x0 : E)
    (hη : 0 ≤ cfg.η) (ha : 1 ≤ cfg.bA) (hb : ∀ j, 1 ≤ cfg.b j) :
    let β := fun j => variance cfg.η M ν σ j / cfg.b j
    ∀ k, Integrable (fun ξ => ‖err cfg g F x0 ξ k‖^2) P ∧
      ∫ ξ, ‖err cfg g F x0 ξ k‖^2 ∂P ≤ σ^2 / cfg.bA +
        ∑ j ∈ Finset.Ico (if cfg.pos k = 0 then cfg.J else cfg.level k) cfg.J, β j := by
  intro β
  have hraw (j : ℕ) : 0 ≤ M * (2^j * cfg.η)^(2*ν) / cfg.b j := by have := H.M_nn; positivity
  have coarse := H.err_moment cfg x0 hη ha hb (fun j hj =>
    Finset.single_le_sum (fun (i : ℕ) (_ : i ∈ Finset.range cfg.J) => hraw i) (Finset.mem_range.mpr hj))
  have hβ (j : ℕ) : 0 ≤ β j := by
    apply div_nonneg _ (Nat.cast_nonneg _)
    exact le_min (by have := H.M_nn; positivity) (by positivity)
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine ⟨(coarse k).1, ?_⟩
    by_cases hk : cfg.pos k = 0
    · simpa [hk] using (coarse k).2
    let j := cfg.level k
    let b := cfg.b j
    have hb0 : (0 : ℝ) < b := by exact_mod_cast hb j
    let Y := {z : E × E // ‖z.1 - z.2‖ ≤ 2^j * cfg.η}
    let pts : (ℕ → Ω) → Y := fun ξ => ⟨(X cfg g x0 0 ξ k, X cfg g x0 0 ξ (cfg.pred k)),
      X_pred_dist hη hk⟩
    have hmpts : Measurable pts := ((measurable_X H.meas x0 0 k).prodMk
      (measurable_X H.meas x0 0 (cfg.pred k))).subtype_mk
    let W := fun (z : Y) ω => (1 / (b : ℝ)) • ((g z.val.1 ω - g z.val.2 ω) -
      (gradient F z.val.1 - gradient F z.val.2))
    have hm1 : Measurable (fun z : Y × Ω => z.1.val.1) :=
      (measurable_subtype_coe.comp measurable_fst).fst
    have hm2 : Measurable (fun z : Y × Ω => z.1.val.2) :=
      (measurable_subtype_coe.comp measurable_fst).snd
    have hg := H.grad_continuous.measurable
    have hp := cfg.pred_lt hk
    have ho : off cfg (cfg.pred k + 1) ≤ off cfg k := off_mono hp
    have hrec := batch_sum_sq p (off cfg k) pts hmpts (fun ξ ξ' h => Subtype.ext
      (Prod.ext (X_congr k h) (X_congr _ (fun i hi => h i (hi.trans_le (off_mono hp.le)))))) _
      (H.measurable_err cfg x0 (cfg.pred k)) (fun ξ ξ' h => by
        unfold err
        rw [D_congr _ (fun i hi => h i (hi.trans_le ho)),
          X_congr _ (fun i hi => h i (hi.trans_le (off_mono hp.le)))])
      (coarse (cfg.pred k)).1 W
      ((((H.meas.comp (hm1.prodMk measurable_snd)).sub (H.meas.comp (hm2.prodMk measurable_snd))).sub
        ((hg.comp hm1).sub (hg.comp hm2))).const_smul _)
      (fun z => (((H.int _).sub (H.int _)).sub (integrable_const _)).smul _)
      (fun z => by
        rw [integral_smul]
        rw [integral_sub (f := fun ω => g z.val.1 ω - g z.val.2 ω) ((H.int _).sub (H.int _)) (integrable_const _), integral_sub (H.int _) (H.int _), H.mean, H.mean]; simp)
      (fun z => by simpa only [W, norm_smul, mul_pow] using
        (H.diff_int z.val.1 z.val.2).const_mul (‖1 / (b : ℝ)‖^2))
      (variance cfg.η M ν σ j / (b : ℝ)^2) (fun z => by
        simp only [W, norm_smul, mul_pow, integral_const_mul, Real.norm_eq_abs,
          one_div]
        rw [abs_of_pos (inv_pos.mpr hb0), inv_pow, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_right (increment H _ _ _ _ z.property) (sq_nonneg _)) b
    have he (ξ : ℕ → Ω) : err cfg g F x0 ξ k = err cfg g F x0 ξ (cfg.pred k) +
        ∑ i ∈ Finset.range b, W (pts ξ) (ξ (off cfg k + i)) := by
      simp only [W, pts, err, D_level hk]
      exact batch_identity (hb j) _ _ _ _ _
    simp_rw [he]
    refine hrec.2.trans ?_
    have hcast : (b : ℝ) * (variance cfg.η M ν σ j / (b : ℝ)^2) = β j := by
      change _ = _ / (b : ℝ)
      field_simp
    rw [hcast, ite_eq_right hk, Finset.sum_eq_sum_Ico_succ_bot (cfg.level_lt hk)]
    have hsub : Finset.Ico (if cfg.pos (cfg.pred k) = 0 then cfg.J else cfg.level (cfg.pred k)) cfg.J
        ⊆ Finset.Ico (j+1) cfg.J := by
      apply Finset.Ico_subset_Ico_left
      split_ifs with hz
      · exact cfg.level_lt hk
      · exact cfg.level_pred_gt hk hz
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hβ i)
    linarith [(ih _ hp).2]

end OracleTemplate.LevelAllocation
