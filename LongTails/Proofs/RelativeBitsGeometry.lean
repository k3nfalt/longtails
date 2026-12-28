import LongTails.Setups.RelativeGradientBits
import Mathlib.Analysis.InnerProductSpace.ProdL2
import LongTails.Proofs.BitBudgetLowerBound

open InnerProductSpace
open scoped RealInnerProductSpace

namespace LongTails.Proofs.RelativeBitsGeometry

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Split (D d m : ℕ) := Space D ≃ₗᵢ[ℝ] WithLp 2 (Space d × Space m)

variable {D d m : ℕ}

noncomputable def partition (h : D = d + m) : Split D d m :=
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let e : (Fin d ⊕ Fin m) ≃ Fin D := Fintype.equivOfCardEq (by simp [h])
  ((b.prod (EuclideanSpace.basisFun (Fin m) ℝ)).reindex e).repr.symm

variable (U : Split D d m)

noncomputable def left (x : Space D) : Space d := (U x).fst
noncomputable def right (x : Space D) : Space m := (U x).snd
noncomputable def pair (v : Space d) (w : Space m) : Space D := U.symm (WithLp.toLp 2 (v, w))

lemma norm_pair (v : Space d) (w : Space m) : ‖pair U v w‖ ^ 2 = ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
  rw [pair, U.symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  rfl

lemma sub_pair (v : Space d) (w : Space m) (v' : Space d) (w' : Space m) :
    pair U v w - pair U v' w' = pair U (v - v') (w - w') := by
  unfold pair
  rw [← map_sub]
  rfl

variable (F : Space d → ℝ) (G : Space m → ℝ)

noncomputable def joint (x : Space D) : ℝ := F (left U x) + G (right U x)

lemma joint_has (hf : Differentiable ℝ F) (hg : Differentiable ℝ G) (x : Space D) :
    HasGradientAt (joint U F G)
      (pair U (gradient F (left U x)) (gradient G (right U x))) x := by
  let l := (WithLp.fstL 2 ℝ (Space d) (Space m)).comp U.toContinuousLinearEquiv.toContinuousLinearMap
  let r := (WithLp.sndL 2 ℝ (Space d) (Space m)).comp U.toContinuousLinearEquiv.toContinuousLinearMap
  have h₁ := HasFDerivAt.comp x (hasGradientAt_iff_hasFDerivAt.mp (hf (l x)).hasGradientAt)
    l.hasFDerivAt
  have h₂ := HasFDerivAt.comp x (hasGradientAt_iff_hasFDerivAt.mp (hg (r x)).hasGradientAt)
    r.hasFDerivAt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert HasFDerivAt.add h₁ h₂ using 1
  · rfl
  ext y
  change ⟪pair U (gradient F (left U x)) (gradient G (right U x)), y⟫ =
    ⟪gradient F (left U x), left U y⟫ + ⟪gradient G (right U x), right U y⟫
  rw [pair, U.symm.inner_map_eq_flip]
  rfl

lemma smooth_joint {L : ℝ} (hL : 0 < L) (hf : Differentiable ℝ F) (hg : Differentiable ℝ G)
    (hF : ∀ x y, ‖gradient F x - gradient F y‖ ≤ L * ‖x - y‖)
    (hG : ∀ x y, ‖gradient G x - gradient G y‖ ≤ L * ‖x - y‖) (x y : Space D) :
    ‖gradient (joint U F G) x - gradient (joint U F G) y‖ ≤ L * ‖x - y‖ := by
  rw [(joint_has U F G hf hg x).gradient, (joint_has U F G hf hg y).gradient, sub_pair]
  have e : ‖x - y‖ ^ 2 =
      ‖left U x - left U y‖ ^ 2 + ‖right U x - right U y‖ ^ 2 := by
    rw [← U.norm_map (x - y), map_sub, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_pair, mul_pow, e, mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) (hF _ _) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (hG _ _) 2)

lemma mask {ρ : ℝ} (hρ : 0 < ρ) (hu : ρ ≤ 1 / 2) (v e : Space d) (w m' : Space m)
    (h : ‖e‖ ^ 2 + ρ * ‖m'‖ ^ 2 ≤ (1 - ρ) * ‖v‖ ^ 2) :
    ‖pair U (v - e) (ρ • (w - m')) - pair U v w‖ ^ 2 ≤
      (1 - ρ) * ‖pair U v w‖ ^ 2 := by
  rw [sub_pair, norm_pair, norm_pair, sub_right_comm, sub_self, zero_sub, norm_neg,
    norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, real_inner_smul_left]
  have hb := mul_nonneg (mul_nonneg hρ.le (show 0 ≤ 1 - ρ by linarith)) (sq_nonneg ‖w - m'‖)
  rw [inner_sub_left, real_inner_self_eq_norm_sq, mul_pow, norm_sub_sq_real, real_inner_comm m' w]
  rw [norm_sub_sq_real, real_inner_comm m' w] at hb
  linarith

end LongTails.Proofs.RelativeBitsGeometry
