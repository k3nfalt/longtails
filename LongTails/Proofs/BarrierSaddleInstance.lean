import LongTails.Proofs.BarrierSaddleCounting
import LongTails.Proofs.BarrierSaddleTuning

namespace LongTails.Proofs.BarrierSaddleInstance

open LongTails.Setups.PointwiseSaddle
open BarrierSaddleTuning BarrierSaddleSimulation ThirdOrderAffineCalculus
open BarrierSaddleLocalization
open RelativeHessianSimulation (axes axes_orthonormal)
open OracleTemplate
open scoped RealInnerProductSpace

variable {p : Params} {m : ℕ}

noncomputable def hard (p : Params) (π : Fin (m + 1) ↪ Fin p.d) (x : Point p) :=
  amp p * objective (wall p m) (axes π) (freq p • x)

noncomputable def replies (p : Params) (π : Fin (m + 1) ↪ Fin p.d) :=
  oracle (amp p) (freq p) (wall p m) π

lemma grad_norm (hp : positive p) (π : Fin (m + 1) ↪ Fin p.d) (x : Point p) :
    ‖gradient (hard p π) x‖ =
      amp p * freq p * ‖gradient (objective (wall p m) (axes π)) (freq p • x)‖ := by
  unfold hard
  rw [scale_gradient (smooth _ _),norm_smul,Real.norm_of_nonneg (mul_pos (amp_pos hp) (freq_pos hp)).le]

lemma growth (hp : positive p) (π : Fin (m + 1) ↪ Fin p.d) (x : Point p) :
    ‖fderiv ℝ (fderiv ℝ (gradient (hard p π))) x‖ ≤ p.L₀ + p.L₁ * ‖gradient (hard p π) x‖ := by
  have ha := amp_pos hp
  have hb := freq_pos hp
  let F := objective (wall p m) (axes π)
  let y := freq p • x
  have h : ‖fderiv ℝ (fderiv ℝ (gradient (hard p π))) x‖ ≤
      amp p * freq p ^ 3 * ‖fderiv ℝ (fderiv ℝ (gradient F)) y‖ := by
    unfold hard
    rw [scale_third (smooth _ _)]
    exact (norm_smul_tensor_le _ _).trans_eq (by rw [abs_of_pos (by positivity)])
  apply h.trans
  rcases scaling hp with h₀ | h₁
  · have ht := absolute (axes_orthonormal π) (wall_large hp m) y
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hp.2.1 (norm_nonneg _)))
    exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ amp p * freq p ^ 3)).trans
      (by linarith)
  · have ht := relative (axes_orthonormal π) (wall_large hp m) y
    rw [grad_norm hp]
    apply le_trans _ (le_add_of_nonneg_left hp.1)
    calc
      _ ≤ amp p * freq p ^ 3 * (2 ^ 73 * ‖gradient F y‖) :=
        mul_le_mul_of_nonneg_left ht (by positivity)
      _ = 2 ^ 73 * freq p ^ 2 * (amp p * freq p * ‖gradient F y‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)

lemma admissible (hp : positive p) {T : ℕ} (ht : 0 < T)
    (hb : (T : ℝ) * 2 ^ 190 ≤ PointwiseSaddleBudget.curvatureCost p)
    (π : Fin (T + 1 + 1) ↪ Fin p.d) : spec.admissible p (hard p π) (replies p π) := by
  refine ⟨?_, growth hp π, ?_, ?_⟩
  · unfold hard
    exact contDiff_const.mul ((smooth _ _).comp (by fun_prop))
  · intro x
    apply le_trans _ (gap_cost hp ht hb)
    unfold hard
    rw [smul_zero, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (gap _ _ _) (amp_pos hp).le
  · intro history seed x
    change RelativeHessianScaling.scaleReply (amp p) (freq p)
      (RelativeHessianOracle.jet (objective (wall p (T + 1)) (axes π)) (freq p • x)) = _
    unfold hard
    rw [scale_gradient (smooth _ _),scale_hessian (smooth _ _)]
    rfl

lemma violation (hp : positive p) (π : Fin (m + 1) ↪ Fin p.d) (x : Point p)
    (hh : ‖freq p • x‖ < wall p m → ∃ i, |⟪axes π i, freq p • x⟫| ≤ 5 / 2)
    (κ : ℝ) (hn : 0 ≤ κ) (hk : ∀ u, -κ * ‖u‖ ^ 2 ≤ ⟪u, fderiv ℝ (gradient (hard p π)) x u⟫) :
    16 * p.ε * p.δ ≤ p.δ * ‖gradient (hard p π) x‖ + p.ε * κ := by
  have hd := hp.2.2.2.2.2
  have he := hp.2.2.2.2.1
  by_cases h : ‖freq p • x‖ < wall p m
  · obtain ⟨i,hi⟩ := hh h
    obtain ⟨u,hu,hu'⟩ := saddle (axes_orthonormal π) _ h i hi
    specialize hk u
    unfold hard at hk
    rw [scale_hessian (smooth _ _),smul_apply,real_inner_smul_right,product hp,hu] at hk
    have hκ : 16 * p.δ ≤ κ := by nlinarith
    nlinarith [mul_nonneg hd.le (norm_nonneg (gradient (hard p π) x))]
  · have hg : 16 * p.ε ≤ ‖gradient (hard p π) x‖ := by
      rw [grad_norm hp]
      exact (outside_scale hp m).trans (mul_le_mul_of_nonneg_left
        (outside (axes_orthonormal π) (wall_large hp m) _ (le_of_not_gt h))
        (mul_pos (amp_pos hp) (freq_pos hp)).le)
    nlinarith

end LongTails.Proofs.BarrierSaddleInstance
