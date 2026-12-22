import LongTails.Proofs.BarrierSaddleCritical
import LongTails.Proofs.RelativeHessianGuard

namespace LongTails.Proofs.BarrierSaddleChain

open BarrierSaddleProfiles BarrierSaddleSwitch BarrierSaddleCritical
open ThirdOrderAffineCalculus ProductCompositionJets
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def gate (i : Fin (m + 1)) (t : ℝ) := if i = 0 then 1 else A t
def g₁ (i : Fin (m + 1)) (t : ℝ) := if i = 0 then 0 else A₁ t
def g₂ (i : Fin (m + 1)) (t : ℝ) := if i = 0 then 0 else A₂ t
def g₃ (i : Fin (m + 1)) (t : ℝ) := if i = 0 then 0 else A₃ t

lemma smooth_gate (i : Fin (m + 1)) : ContDiff ℝ 3 (gate i) := by
  unfold gate
  by_cases hi : i = 0
  · simpa only [hi,ite_true] using (contDiff_const (c := (1 : ℝ)) : ContDiff ℝ 3 (fun _ : ℝ => (1 : ℝ)))
  · simpa only [hi,ite_false] using smooth_A

lemma dg (i : Fin (m + 1)) (t : ℝ) : HasDerivAt (gate i) (g₁ i t) t := by
  unfold gate g₁
  by_cases hi : i = 0
  · simp only [hi,ite_true]; exact hasDerivAt_const _ _
  · simp only [hi,ite_false]; exact dA _

lemma dg₁ (i : Fin (m + 1)) (t : ℝ) : HasDerivAt (g₁ i) (g₂ i t) t := by
  unfold g₁ g₂
  by_cases hi : i = 0
  · simp only [hi,ite_true]; exact hasDerivAt_const _ _
  · simp only [hi,ite_false]; exact dA₁ _

lemma dg₂ (i : Fin (m + 1)) (t : ℝ) : HasDerivAt (g₂ i) (g₃ i t) t := by
  unfold g₂ g₃
  by_cases hi : i = 0
  · simp only [hi,ite_true]; exact hasDerivAt_const _ _
  · simp only [hi,ite_false]; exact dA₂ _

def link (v : Fin (m + 1) → E) (i : Fin (m + 1)) (x : E) :=
  RidgeJets.value B (v i) x -
    RidgeJets.value (gate i) (v (i - 1)) x * RidgeJets.value P (v i) x

def chain (v : Fin (m + 1) → E) (x : E) := ∑ i, link v i x

def weight (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) := gate i ⟪v (i - 1), x⟫

def reward (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) :=
  if i + 1 = 0 then 0 else P ⟪v (i + 1), x⟫

lemma weight_nonneg (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) : 0 ≤ weight v x i := by
  unfold weight gate
  split
  · norm_num
  · exact (A_bounds _).1

lemma reward_nonneg (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) : 0 ≤ reward v x i := by
  unfold reward
  split
  · exact le_rfl
  · exact (BarrierSaddleBounds.values _).2.1

lemma smooth_link (v : Fin (m + 1) → E) (i : Fin (m + 1)) : ContDiff ℝ 3 (link v i) :=
  (RidgeJets.smooth smooth_B _).sub
    ((RidgeJets.smooth (smooth_gate i) _).mul (RidgeJets.smooth smooth_P _))

lemma smooth (v : Fin (m + 1) → E) : ContDiff ℝ 3 (chain v) :=
  ContDiff.sum (fun i _ => smooth_link v i)

lemma prev_lt {i : Fin (m + 1)} (hi : i ≠ 0) : (i - 1).val < i.val := by
  rw [Fin.val_sub_one_of_ne_zero hi]
  have h : i.val ≠ 0 := fun he => hi (Fin.ext he)
  omega

variable [CompleteSpace E] [FiniteDimensional ℝ E]
variable {v : Fin (m + 1) → E}

lemma link_gradient (hv : Orthonormal ℝ v) (x : E) (i j : Fin (m + 1)) :
    ⟪gradient (link v i) x, v j⟫ =
      (if i = j then B₁ ⟪v i, x⟫ - weight v x i * P₁ ⟪v i, x⟫ else 0) -
      (if i = j + 1 then g₁ i ⟪v (i - 1), x⟫ * P ⟪v i, x⟫ else 0) := by
  have hG := RidgeJets.smooth (smooth_gate i) (v (i - 1))
  have hP := RidgeJets.smooth smooth_P (v i)
  unfold link
  rw [difference_gradient (RidgeJets.smooth smooth_B _) (hG.mul hP), product_gradient hG hP]
  simp only [RidgeJets.gradient_eq dB, RidgeJets.gradient_eq dP, RidgeJets.gradient_eq (dg i),
    inner_sub_left, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp hv,
    RidgeJets.value, weight, sub_eq_iff_eq_add]
  split_ifs <;> ring

set_option maxHeartbeats 600000 in
lemma link_hessian (hv : Orthonormal ℝ v) (x : E) (i j : Fin (m + 1)) :
    ⟪fderiv ℝ (gradient (link v i)) x (v j), v j⟫ =
      (if i = j then B₂ ⟪v i, x⟫ - weight v x i * P₂ ⟪v i, x⟫ else 0) -
      (if i = j + 1 then g₂ i ⟪v (i - 1), x⟫ * P ⟪v i, x⟫ else 0) := by
  have hG := RidgeJets.smooth (smooth_gate i) (v (i - 1))
  have hP := RidgeJets.smooth smooth_P (v i)
  unfold link
  rw [difference_hessian (RidgeJets.smooth smooth_B _) (hG.mul hP), sub_apply,
    product_hessian_apply hG hP]
  simp only [RidgeJets.gradient_eq dP, RidgeJets.gradient_eq (dg i),
    RidgeJets.hessian_apply smooth_B dB dB₁, RidgeJets.hessian_apply smooth_P dP dP₁,
    RidgeJets.hessian_apply (smooth_gate i) (dg i) (dg₁ i), inner_sub_left, inner_add_left,
    real_inner_smul_left, orthonormal_iff_ite.mp hv, RidgeJets.value, weight, sub_eq_iff_eq_add]
  split_ifs with h k
  · have hi : i = 0 := by
      by_contra hn
      have he : i - 1 = i := (sub_eq_iff_eq_add.mpr k).trans h.symm
      have := prev_lt hn
      rw [he] at this
      exact lt_irrefl _ this
    rw [g₁, ite_eq_left hi]
    ring
  all_goals ring

lemma gradient_coordinate (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1)) :
    ⟪gradient (chain v) x + x, v j⟫ = slope ⟪v j, x⟫ (weight v x j) (reward v x j) := by
  unfold chain
  rw [sum_gradient Finset.univ (f := link v) (fun i _ => smooth_link v i),
    inner_add_left, sum_inner, real_inner_comm (v j) x]
  simp only [link_gradient hv, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_sub_cancel_right, BarrierSaddleCritical.slope, g₁, reward]
  split <;> ring

lemma hessian_coordinate (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1)) :
    ⟪fderiv ℝ (gradient (chain v)) x (v j), v j⟫ =
      B₂ ⟪v j, x⟫ - weight v x j * P₂ ⟪v j, x⟫ - A₂ ⟪v j, x⟫ * reward v x j := by
  unfold chain
  rw [sum_hessian Finset.univ (f := link v) (fun i _ => smooth_link v i),
    sum_apply, sum_inner]
  simp only [link_hessian hv, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, add_sub_cancel_right, g₂, reward]
  split <;> ring

lemma negative (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1)) (hj : |⟪v j, x⟫| ≤ 5 / 2) :
    ∃ i, ⟪fderiv ℝ (gradient (chain v)) x (v i), v i⟫ ≤ -2 := by
  classical
  let s := Finset.univ.filter fun i => |⟪v i, x⟫| ≤ 5 / 2
  obtain ⟨i, hi, hmin⟩ := s.exists_min_image Fin.val ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  have ht := (Finset.mem_filter.mp hi).2
  have hw : 1 / 2 ≤ weight v x i := by
    unfold weight gate
    split
    · norm_num
    · rename_i hn
      apply A_half
      exact le_of_not_ge fun h => (prev_lt hn).not_ge (hmin _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, h⟩))
  obtain ⟨hb,hp⟩ := frontier ht
  refine ⟨i, ?_⟩
  rw [hessian_coordinate hv, hp]
  linarith [mul_nonneg (A_convex ht) (reward_nonneg v x i)]

end
end LongTails.Proofs.BarrierSaddleChain
