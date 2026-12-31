import LongTails.Proofs.PowerMarginJet

open Real Finset Polynomial

namespace LongTails.Proofs.PowerMarginJet

lemma exp_bound (x : ℝ) (j : ℕ) : |(x⁻¹)^j * expNegInvGlue x| ≤ (j.factorial : ℝ) := by
  rcases le_or_gt x 0 with h|h
  · rw [expNegInvGlue.zero_of_nonpos h,mul_zero,abs_zero]
    positivity
  rw [expNegInvGlue,ite_eq_right h.not_ge,exp_neg,← div_eq_mul_inv,abs_of_pos (by positivity),
    div_le_iff₀ (exp_pos _),mul_comm]
  exact (div_le_iff₀ (by positivity)).mp (Real.pow_div_factorial_le_exp _ (by positivity) j)

lemma one_more (j : ℕ) (p : ℝ[X]) :
    iteratedDeriv (j+1) (fun x : ℝ => p.eval x⁻¹ * expNegInvGlue x) =
    iteratedDeriv j (fun x : ℝ => (X^2*(p-derivative p)).eval x⁻¹ * expNegInvGlue x) := by
  rw [iteratedDeriv_succ']
  exact congrArg (iteratedDeriv j) (funext fun x =>
    (expNegInvGlue.hasDerivAt_polynomial_eval_inv_mul p x).deriv)

lemma glue_bound (x : ℝ) {k : ℕ} (hk : k ≤ 3) :
    |iteratedDeriv k expNegInvGlue x| ≤ 2048 := by
  have h : iteratedDeriv k expNegInvGlue =
      iteratedDeriv k (fun t : ℝ => (1 : ℝ[X]).eval t⁻¹ * expNegInvGlue t) := by simp
  rw [h]
  have h₀ := exp_bound x 0
  have h₂ := exp_bound x 2
  have h₃ := exp_bound x 3
  have h₄ := exp_bound x 4
  have h₅ := exp_bound x 5
  have h₆ := exp_bound x 6
  simp only [abs_le] at h₀ h₂ h₃ h₄ h₅ h₆
  norm_num [Nat.factorial,← inv_pow] at h₀ h₂ h₃ h₄ h₅ h₆
  interval_cases k
  · simp only [iteratedDeriv_zero,eval_one,one_mul,abs_le]; constructor <;> linarith
  · rw [one_more 0]
    rw [abs_le]; norm_num [derivative_mul,derivative_X_pow,← inv_pow]; constructor <;> linarith
  · rw [one_more 1,one_more 0]
    rw [abs_le]; norm_num [derivative_mul,derivative_X_pow,← inv_pow]; constructor <;> linarith
  · rw [one_more 2,one_more 1,one_more 0]
    rw [abs_le]; norm_num [derivative_mul,derivative_X_pow,← inv_pow]; constructor <;> linarith

noncomputable def denom (x : ℝ) := expNegInvGlue x + expNegInvGlue (1-x)

lemma denom_min (x : ℝ) : 1/16 ≤ denom x := by
  have ht : 1/16 ≤ expNegInvGlue (1/2) := by
    norm_num [expNegInvGlue,exp_neg]
    have h : exp 2 ≤ 16 := by
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [exp_one_lt_d9,exp_pos 1]
    simpa only [one_div] using one_div_le_one_div_of_le (exp_pos _) h
  rcases le_total (1/2:ℝ) x with h|h
  · exact ht.trans ((expNegInvGlue.monotone h).trans
      (le_add_of_nonneg_right (expNegInvGlue.nonneg _)))
  exact ht.trans ((expNegInvGlue.monotone (show 1/2 ≤ 1-x by linarith)).trans
    (le_add_of_nonneg_left (expNegInvGlue.nonneg _)))

lemma denom_smooth (k : ℕ) : ContDiff ℝ k denom :=
  expNegInvGlue.contDiff.add (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

lemma denom_bound (x : ℝ) {k : ℕ} (hk : k ≤ 3) :
    |iteratedDeriv k denom x| ≤ 4096 := by
  have hd : ContDiff ℝ k (fun t : ℝ => expNegInvGlue (1-t)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  unfold denom
  rw [iteratedDeriv_fun_add expNegInvGlue.contDiff.contDiffAt hd.contDiffAt,
    iteratedDeriv_comp_const_sub]
  refine (abs_add_le _ _).trans ?_
  simp only [smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  linarith only [glue_bound x hk,glue_bound (1-x) hk]

end LongTails.Proofs.PowerMarginJet
