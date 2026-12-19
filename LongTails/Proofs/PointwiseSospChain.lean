import LongTails.Proofs.PointwiseSospLinks
import LongTails.Proofs.RelativeHessianGuard
import LongTails.Proofs.RelativeHessianJetBounds

namespace LongTails.Proofs.PointwiseSospChain

open PointwiseSospProfiles PointwiseSospLinks PointwiseSospWells ThirdOrderAffineCalculus
open scoped RealInnerProductSpace

noncomputable section

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def prev (i : Fin (m + 1)) : Fin (m + 1) := ⟨i.val - 1, by omega⟩

def switch (i : Fin (m + 1)) : Profile :=
  if i = 0 then quad 0 0 1 else trigger

def link (a : Profile) (u v x : E) : ℝ :=
  RidgeJets.value well.f v x - RidgeJets.value a.f u x * RidgeJets.value reward.f v x

def node (v : Fin (m + 1) → E) (i : Fin (m + 1)) := link (switch i) (v (prev i)) (v i)

def chain (v : Fin (m + 1) → E) (x : E) : ℝ := ∑ i, node v i x

def incoming (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) :=
  (switch i).f ⟪v (prev i), x⟫

def outgoing (v : Fin (m + 1) → E) (x : E) (i j : Fin (m + 1)) :=
  if prev i = j ∧ i ≠ 0 then reward.f ⟪v i, x⟫ else 0

def weight (v : Fin (m + 1) → E) (x : E) (j : Fin (m + 1)) :=
  ∑ i, outgoing v x i j

lemma prev_lt {i : Fin (m + 1)} (h : i ≠ 0) : prev i < i := by
  have hz : (0 : Fin (m + 1)).val = 0 := rfl
  simp only [prev, Fin.lt_def]
  omega

lemma prev_succ (i : Fin m) : prev i.succ = i.castSucc := by
  ext
  simp [prev]

lemma switch_bound (i : Fin (m + 1)) (t : ℝ) : Bounded (switch i) t (2 ^ 73) := by
  unfold switch
  split_ifs
  · norm_num [Bounded, quad]
  · exact (trigger_bound t).weaken (by norm_num)

lemma incoming_nonneg (v : Fin (m + 1) → E) (x : E) (i : Fin (m + 1)) :
    0 ≤ incoming v x i := by
  by_cases hi : i = 0
  · simp [incoming, switch, hi, quad]
  simpa only [incoming, switch, ite_eq_right hi] using trigger_nonneg ⟪v (prev i), x⟫

lemma weight_nonneg (v : Fin (m + 1) → E) (x : E) (j : Fin (m + 1)) :
    0 ≤ weight v x j := by
  apply Finset.sum_nonneg
  intro i _
  unfold outgoing
  split_ifs
  · exact reward_nonneg _
  · exact le_rfl

lemma link_smooth (a : Profile) (u v : E) : ContDiff ℝ 3 (link a u v) :=
  (RidgeJets.smooth well.smooth v).sub
    ((RidgeJets.smooth a.smooth u).mul (RidgeJets.smooth reward.smooth v))

lemma node_smooth (v : Fin (m + 1) → E) (i : Fin (m + 1)) : ContDiff ℝ 3 (node v i) :=
  link_smooth _ _ _

lemma chain_smooth (v : Fin (m + 1) → E) : ContDiff ℝ 3 (chain v) :=
  ContDiff.sum (fun i _ => node_smooth v i)

variable [CompleteSpace E] [FiniteDimensional ℝ E] {v : Fin (m + 1) → E}

lemma node_grad (hv : Orthonormal ℝ v) (x : E) (i j : Fin (m + 1)) :
    ⟪gradient (node v i) x, v j⟫ =
      (if i = j then well.g ⟪v j, x⟫ - incoming v x j * reward.g ⟪v j, x⟫ else 0) -
        trigger.g ⟪v j, x⟫ * outgoing v x i j := by
  unfold node link
  rw [difference_gradient (RidgeJets.smooth well.smooth _)
    ((RidgeJets.smooth (switch i).smooth _).mul (RidgeJets.smooth reward.smooth _)),
    ProductCompositionJets.product_gradient (RidgeJets.smooth (switch i).smooth _)
      (RidgeJets.smooth reward.smooth _)]
  simp only [RidgeJets.gradient_eq well.d₁, RidgeJets.gradient_eq reward.d₁,
    RidgeJets.gradient_eq (switch i).d₁, inner_sub_left, inner_add_left, real_inner_smul_left,
    orthonormal_iff_ite.mp hv, RidgeJets.value, incoming, outgoing]
  by_cases hi : i = 0
  · subst i
    by_cases hj : (0 : Fin (m + 1)) = j
    · subst j
      simp [switch, quad]
    · simp [hj, switch, quad]
  by_cases he : i = j
  · subst j
    simp [ne_of_lt (prev_lt hi)]
  by_cases hp : prev i = j
  · subst j
    simp [switch, hi, he, mul_comm]
  simp [hp, he]

lemma node_hess (hv : Orthonormal ℝ v) (x : E) (i j : Fin (m + 1)) :
    ⟪fderiv ℝ (gradient (node v i)) x (v j), v j⟫ =
      (if i = j then well.h ⟪v j, x⟫ - incoming v x j * reward.h ⟪v j, x⟫ else 0) -
        trigger.h ⟪v j, x⟫ * outgoing v x i j := by
  unfold node link
  rw [difference_hessian (RidgeJets.smooth well.smooth _)
    ((RidgeJets.smooth (switch i).smooth _).mul (RidgeJets.smooth reward.smooth _)),
    sub_apply, ProductCompositionJets.product_hessian_apply
      (RidgeJets.smooth (switch i).smooth _) (RidgeJets.smooth reward.smooth _)]
  simp only [RidgeJets.gradient_eq reward.d₁, RidgeJets.gradient_eq (switch i).d₁,
    RidgeJets.hessian_apply well.smooth well.d₁ well.d₂,
    RidgeJets.hessian_apply reward.smooth reward.d₁ reward.d₂,
    RidgeJets.hessian_apply (switch i).smooth (switch i).d₁ (switch i).d₂,
    inner_sub_left, inner_add_left, real_inner_smul_left, orthonormal_iff_ite.mp hv,
    RidgeJets.value, incoming, outgoing]
  by_cases hi : i = 0
  · subst i
    by_cases hj : (0 : Fin (m + 1)) = j
    · subst j
      simp [switch, quad]
    · simp [hj, switch, quad]
  by_cases he : i = j
  · subst j
    simp [ne_of_lt (prev_lt hi)]
  by_cases hp : prev i = j
  · subst j
    simp [switch, hi, he, mul_comm]
  simp [hp, he]

lemma grad (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1)) :
    ⟪gradient (chain v) x, v j⟫ =
      well.g ⟪v j, x⟫ - incoming v x j * reward.g ⟪v j, x⟫ -
        trigger.g ⟪v j, x⟫ * weight v x j := by
  unfold chain weight
  rw [sum_gradient _ (fun i _ => node_smooth v i), sum_inner]
  simp only [node_grad hv, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma hess (hv : Orthonormal ℝ v) (x : E) (j : Fin (m + 1)) :
    ⟪fderiv ℝ (gradient (chain v)) x (v j), v j⟫ =
      well.h ⟪v j, x⟫ - incoming v x j * reward.h ⟪v j, x⟫ -
        trigger.h ⟪v j, x⟫ * weight v x j := by
  unfold chain weight
  rw [sum_hessian _ (fun i _ => node_smooth v i), sum_apply, sum_inner]
  simp only [node_hess hv, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

lemma hidden_curvature (hv : Orthonormal ℝ v) (x : E)
    (hex : ∃ i, |⟪v i, x⟫| ≤ 13 / 20) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪fderiv ℝ (gradient (chain v)) x w, w⟫ ≤ -2 := by
  let s := Finset.univ.filter (fun i => |⟪v i, x⟫| ≤ 13 / 20)
  have hs : s.Nonempty := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  let j := s.min' hs
  have hj := (Finset.mem_filter.mp (s.min'_mem hs)).2
  change |⟪v j, x⟫| ≤ 13 / 20 at hj
  have ha : 1 / 2 ≤ incoming v x j := by
    by_cases hz : j = 0
    · norm_num [incoming, switch, hz, quad]
    have hlarge : 13 / 20 ≤ |⟪v (prev j), x⟫| := by
      by_contra! hn
      exact (not_le_of_gt (prev_lt hz)) (s.min'_le _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hn.le⟩))
    simpa only [incoming, switch, ite_eq_right hz] using trigger_large hlarge
  refine ⟨v j, hv.norm_eq_one _, ?_⟩
  rw [hess hv, (reward_small (by linarith : |⟪v j, x⟫| ≤ 7 / 10)).2.2.1]
  linarith only [ha, (abs_le.mp (well_bound ⟪v j, x⟫).2.2.1).2,
    mul_nonneg (trigger_convex hj) (weight_nonneg v x j)]

end

end LongTails.Proofs.PointwiseSospChain
