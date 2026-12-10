import LongTails.Proofs.StrongGrowthSplitCount

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex

noncomputable def retention (p : Params) : ℝ := 1-1/(8*(scale p)^2)

noncomputable def baseRisk (p : Params) : ℝ := Real.exp (-13*confidence p/64)

lemma retention_mem (p : Params) (hR : 0 < p.R) :
    0 ≤ retention p ∧ retention p ≤ 1 := by
  have hj := scale_ge_one p hR
  have hj2 : 1 ≤ (scale p)^2 := by nlinarith
  have hd : 0 < 8*(scale p)^2 := by linarith
  exact ⟨sub_nonneg.mpr ((div_le_one hd).mpr (by linarith)), sub_le_self _ (by positivity)⟩

lemma confidence_budget (p : Params) (hR : 0 < p.R) (h1 : 0 ≤ p.L1)
    (hd : 0 < p.δ) (hd1 : p.δ < 1) :
    baseRisk p + 3/2*(retention p)^(horizon p) +
      (3*(1/2:ℝ)^(groups p+1))*(2*(horizon p:ℝ)) ≤ p.δ := by
  let J := scale p
  let K : ℝ := horizon p
  let Q := confidence p
  let D := Real.log (4/p.δ)
  have hD : 0 ≤ D := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have hQ : Q = 256*(1+D) := rfl
  have hq : 0 < Q := by linarith
  have he : Real.exp (-D) = p.δ/4 := by rw [Real.exp_neg,Real.exp_log (div_pos (by norm_num) hd)]; field_simp
  have hβ : baseRisk p ≤ p.δ/4 := by
    rw [← he]; apply Real.exp_le_exp.mpr; change -13*Q/64 ≤ -D; linarith
  have hj : 1 ≤ J := scale_ge_one p hR
  have hs := slope_pos p hR
  have hj2 : J^2 = 1+slope p*p.R := Real.sq_sqrt (by positivity)
  have hjs : J^2 ≤ 2+p.L1*p.R := by
    rw [hj2, slope, max_mul_of_nonneg _ _ hR.le, inv_mul_cancel₀ hR.ne']
    cases le_total (p.L1*p.R) 1 with
    | inl h => rw [max_eq_right h]; nlinarith only [mul_nonneg h1 hR.le]
    | inr h => rw [max_eq_left h]; linarith
  have hK : 2^60*Q*(2+p.L1*p.R+Real.sqrt (p.L0*p.R^2/p.ε)) ≤ K := Nat.le_ceil _
  have hκ : 8*J^2*D ≤ K := by
    nlinarith only [hK, mul_le_mul_of_nonneg_left hjs hq.le,
      mul_nonneg hq.le (Real.sqrt_nonneg (p.L0*p.R^2/p.ε)),
      mul_nonneg (sq_nonneg J) (show 0 ≤ Q-8*D by linarith),
      mul_nonneg hq.le (sq_nonneg J)]
  have hγ := (retention_mem p hR).1
  have hpow : retention p ^ horizon p ≤ p.δ/4 := by
    rw [← he]
    calc
      _ ≤ (Real.exp (-(1/(8*J^2))))^(horizon p) := by
        apply pow_le_pow_left₀ hγ
        have hh := Real.add_one_le_exp (-(1/(8*J^2)))
        change 1-1/(8*J^2) ≤ _
        linarith
      _ = Real.exp (-(K/(8*J^2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ _ := by
        apply Real.exp_le_exp.mpr
        exact neg_le_neg ((le_div_iff₀ (by positivity : 0 < 8*J^2)).mpr (by linarith))
  let H := 8*(K+1)/p.δ
  have hk : 0 ≤ K := Nat.cast_nonneg _
  have hH : 0 < H := by dsimp [H]; positivity
  have hH1 : 1 ≤ H := (le_div_iff₀ hd).mpr (by linarith)
  have hn : 2*Real.log H ≤ (groups p : ℝ) := Nat.le_ceil _
  have hn0 : 0 ≤ (groups p : ℝ) := Nat.cast_nonneg _
  have hlog2 : 1/2 ≤ Real.log 2 := by
    have hh := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at hh ⊢
    exact hh
  have htail : (1/2:ℝ)^(groups p) ≤ 1/H := by
    rw [show (1/2:ℝ) = Real.exp (-Real.log 2) by rw [Real.exp_neg,Real.exp_log (by norm_num)]; ring,
      ← Real.exp_nat_mul, ← Real.exp_log hH, one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.mpr
    nlinarith only [hn, mul_le_mul_of_nonneg_left hlog2 hn0]
  have hm := mul_le_mul_of_nonneg_right htail hk
  have hKH : K ≤ H*p.δ/8 := by dsimp [H]; field_simp; linarith
  have hx : 1/H*K ≤ p.δ/8 := by
    rw [one_div_mul_eq_div,div_le_iff₀ hH]
    linarith
  rw [pow_succ]
  linarith only [hβ,hpow,hm,hx,hd]

end OracleTemplate.StrongGrowthSplit
