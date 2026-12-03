import LongTails.Proofs.SeparableLogisticPublicGeometry
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open scoped RealInnerProductSpace
open LongTails.Setups.SeparableLogisticLossGDPublicData
open LongTails.Algorithms.SeparableLogisticPublicCertificate

namespace LongTails.Proofs.SeparableLogisticPublicLipschitz

noncomputable def smoothness (p : Params) : ℝ := (∑ i, ‖signed p i‖^2)/(p.n:ℝ)

private lemma scalar_bound {f d : ℝ → ℝ} (hd : ∀ x, HasDerivAt f (d x) x)
    (hb : ∀ x, |d x| ≤ 1) (x y : ℝ) : |f x - f y| ≤ |x-y| := by
  simpa only [Real.norm_eq_abs,one_mul] using
    (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le (C := (1:ℝ))
      (fun x _ => (hd x).differentiableAt) (fun x _ => by rw [(hd x).deriv,Real.norm_eq_abs]; exact hb x)
      (Set.mem_univ y) (Set.mem_univ x)

lemma sigmoid_diff (x y : ℝ) : |Real.sigmoid x-Real.sigmoid y| ≤ |x-y| := by
  apply scalar_bound Real.hasDerivAt_sigmoid
  intro z
  rw [abs_of_nonneg (mul_nonneg (Real.sigmoid_nonneg _) (sub_nonneg.mpr (Real.sigmoid_le_one _)))]
  exact (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith [Real.sigmoid_nonneg z])).trans
    (Real.sigmoid_le_one _)

lemma log_exp_diff (x y : ℝ) : |Real.log (1+Real.exp x) - Real.log (1+Real.exp y)| ≤ |x-y| := by
  apply scalar_bound (f := fun z => Real.log (1+Real.exp z)) (d := fun z => Real.exp z / (1+Real.exp z))
  · intro z
    exact ((Real.hasDerivAt_exp z).const_add 1).log (by positivity)
  · intro z
    rw [abs_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    linarith

private lemma score_diff (p : Params) (u v : Point p) (i : Fin p.n) :
    |-⟪u,signed p i⟫ - -⟪v,signed p i⟫| ≤ ‖u-v‖*‖signed p i‖ := by
  rw [neg_sub_neg,← inner_sub_left,norm_sub_rev u v]
  exact abs_real_inner_le_norm _ _

lemma loss_diff (p : Params) (u v : Point p) :
    |loss p u-loss p v| ≤ rowBound p*‖u-v‖ := by
  have hn : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  unfold loss rowBound
  rw [← sub_div,abs_div,abs_of_pos hn,div_mul_eq_mul_div,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply div_le_div_of_nonneg_right _ hn.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  exact (log_exp_diff _ _).trans ((score_diff p u v i).trans_eq (mul_comm _ _))

lemma gradient_diff (p : Params) (u v : Point p) :
    ‖gradient p u-gradient p v‖ ≤ smoothness p*‖u-v‖ := by
  have hn : 0 < (p.n:ℝ) := by exact_mod_cast p.n.pos
  unfold gradient smoothness
  rw [neg_sub_neg,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),
    div_eq_inv_mul,mul_assoc,Finset.sum_mul,← Finset.sum_sub_distrib]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [← sub_smul,norm_smul,Real.norm_eq_abs]
  have h := (sigmoid_diff _ _).trans (score_diff p v u i)
  rw [norm_sub_rev v u] at h
  exact (mul_le_mul_of_nonneg_right h (norm_nonneg _)).trans_eq (by ring)

lemma value_diff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (q : Quadratic E) {S : ℝ} {u v : E} (hu : ‖u‖ ≤ S) (hv : ‖v‖ ≤ S) :
    |q.value u-q.value v| ≤ (‖q.linear‖+2*|q.curvature| *S)*‖u-v‖ := by
  have hi : |⟪q.linear,u-v⟫| ≤ ‖q.linear‖*‖u-v‖ := abs_real_inner_le_norm _ _
  have hsq : |‖u‖^2-‖v‖^2| ≤ (2*S)*‖u-v‖ := by
    rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by linarith [norm_nonneg u])
  rw [show q.value u-q.value v = ⟪q.linear,u-v⟫-q.curvature*(‖u‖^2-‖v‖^2) by
    simp only [Quadratic.value,inner_sub_right]; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  nlinarith only [hi,mul_le_mul_of_nonneg_left hsq (abs_nonneg q.curvature)]

end LongTails.Proofs.SeparableLogisticPublicLipschitz
