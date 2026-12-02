import LongTails.Proofs.GaussNewtonThreeSquaresPL

open Set

namespace LongTails.Proofs.GaussNewtonStationarity

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace E] [CompleteSpace Y] in
lemma norm_step_descent (F : E → Y) (J : E → E →L[ℝ] Y) {L β : ℝ}
    (hL : 0 ≤ L) (hβ : L ≤ β) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hh : IsMinOn (GaussNewtonWeakConvexity.normModel F J β x) univ h) :
    L / 2 * ‖h‖ ^ 2 ≤ ‖F x‖ - ‖F (x + h)‖ := by
  have hg := GaussNewtonWeakConvexity.normModel_gap F J β x h hh
  have hm := GaussNewtonWeakConvexity.normModel_majorization F J hL hβ hF hJ x h
  nlinarith [mul_nonneg (sub_nonneg.mpr hβ) (sq_nonneg ‖h‖)]

omit [CompleteSpace E] [CompleteSpace Y] in
lemma squared_step_descent (F : E → Y) (J : E → E →L[ℝ] Y) {L lam : ℝ}
    (hL : 0 ≤ L) (hF : ∀ x, HasFDerivAt F (J x) x)
    (hJ : ∀ x y, ‖J x - J y‖ ≤ L * ‖x - y‖) (x h : E)
    (hr : 0 < ‖F x‖) (hlam : L * ‖F x‖ ≤ lam)
    (hh : IsMinOn (GaussNewtonThreeSquaresPL.squaredModel F J lam x) univ h) :
    L / 2 * ‖h‖ ^ 2 ≤ ‖F x‖ - ‖F (x + h)‖ := by
  have hg := OracleTemplate.Composite.strong_minimum_bound
    (GaussNewtonThreeSquaresPL.squaredModel_strong F J lam x) hh 0
  have hm := GaussNewtonThreeSquaresPL.upperModel_majorization F J hL hF hJ x h hr hlam
  simp only [GaussNewtonThreeSquaresPL.squaredModel, map_zero, add_zero, norm_zero,
    zero_pow (by norm_num : 2 ≠ 0), mul_zero, norm_neg, zero_sub] at hg
  have hm' := (le_div_iff₀ (show 0 < 2 * ‖F x‖ by positivity)).mp hm
  dsimp [GaussNewtonThreeSquaresPL.upperModel, GaussNewtonThreeSquaresPL.squaredModel] at hm'
  have hlam' := mul_le_mul_of_nonneg_right hlam (sq_nonneg ‖h‖)
  have hd : ‖F x‖ * (L / 2 * ‖h‖ ^ 2) ≤ ‖F x‖ * (‖F x‖ - ‖F (x + h)‖) := by
    nlinarith
  exact (mul_le_mul_iff_right₀ hr).mp hd

lemma energy_bound {f a : ℕ → ℝ} {L c Δ : ℝ} (_hL : 0 ≤ L)
    (hlower : ∀ k, c ≤ f k) (hinitial : f 0 ≤ c + Δ)
    (hstep : ∀ k, L / 2 * (a k) ^ 2 ≤ f k - f (k + 1)) (K : ℕ) :
    ∑ k ∈ Finset.range K, L / 2 * (a k) ^ 2 ≤ Δ := by
  have htel : ∀ n, (∑ k ∈ Finset.range n, L / 2 * (a k) ^ 2) ≤ f 0 - f n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      linarith [hstep n]
  linarith [htel K, hlower K]

lemma exists_small_step {f a : ℕ → ℝ} {L c Δ ε : ℝ} (hL : 0 < L)
    (hε : 0 < ε) (ha : ∀ k, 0 ≤ a k) (hlower : ∀ k, c ≤ f k)
    (hinitial : f 0 ≤ c + Δ)
    (hstep : ∀ k, L / 2 * (a k) ^ 2 ≤ f k - f (k + 1))
    (K : ℕ) (hKpos : 0 < K) (hK : 2 * L * Δ / ε ^ 2 ≤ K) :
    ∃ k < K, L * a k ≤ ε := by
  by_contra hn
  push Not at hn
  have hterm (k : ℕ) (hk : k ∈ Finset.range K) :
      ε ^ 2 / (2 * L) < L / 2 * (a k) ^ 2 := by
    have hk' := hn k (Finset.mem_range.mp hk)
    apply (div_lt_iff₀ (by positivity : 0 < 2 * L)).mpr
    nlinarith [sq_lt_sq₀ hε.le (mul_nonneg hL.le (ha k)) |>.mpr hk']
  have hs := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (Nat.ne_of_gt hKpos)) hterm
  have he := energy_bound hL.le hlower hinitial hstep K
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have hKs := (div_le_iff₀ (sq_pos_of_pos hε)).mp hK
  have hprod : (K : ℝ) * (ε ^ 2 / (2 * L)) ≥ Δ := by
    have heq : (K : ℝ) * (ε ^ 2 / (2 * L)) = (K * ε ^ 2) / (2 * L) := by ring
    rw [heq]
    apply (le_div_iff₀ (by positivity : 0 < 2 * L)).mpr
    nlinarith
  linarith

end LongTails.Proofs.GaussNewtonStationarity
