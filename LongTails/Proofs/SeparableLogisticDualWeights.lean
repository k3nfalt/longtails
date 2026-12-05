import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic

open scoped RealInnerProductSpace BigOperators

namespace LongTails.Proofs.SeparableLogisticDualWeights

lemma exists_weights {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] [Nonempty ι] (x : ι → E) (u : E) {g : ℝ} (hg : 0 < g)
    (hu : ‖u‖ ≤ 1) (hsep : ∀ i, g ≤ ⟪u, x i⟫) :
    ∃ w : ι → ℝ, (∀ i, 0 ≤ w i) ∧ ∑ i, w i ≤ 1 / g ^ 2 ∧
      ∀ i, 1 ≤ ∑ j, w j * ⟪x j, x i⟫ := by
  classical
  let K := convexHull ℝ (Set.range x)
  have hc : Convex ℝ K := convex_convexHull ..
  have inside (i : ι) : x i ∈ K := subset_convexHull ℝ _ (Set.mem_range_self i)
  obtain ⟨v, hv, hm⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨_, inside (Classical.arbitrary ι)⟩ ((Set.finite_range x).isCompact_convexHull ℝ).isComplete hc 0
  have vari := (norm_eq_iInf_iff_real_inner_le_zero hc hv).mp hm
  change v ∈ convexHull ℝ (Set.range x) at hv
  rw [convexHull_range_eq_exists_affineCombination] at hv
  obtain ⟨s, a, ha, hsum, hv⟩ := hv
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum] at hv
  have ip : g ≤ ⟪u, v⟫ := by
    rw [← hv, inner_sum]
    simp only [real_inner_smul_right]
    calc
      g = ∑ i ∈ s, a i * g := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsep i) (ha i hi)
  have vlarge := ip.trans ((real_inner_le_norm u v).trans <|
    (mul_le_mul_of_nonneg_right hu (norm_nonneg v)).trans_eq (one_mul _))
  have hd : 0 < ‖v‖ ^ 2 := pow_pos (hg.trans_le vlarge) 2
  refine ⟨fun i => if i ∈ s then a i / ‖v‖ ^ 2 else 0, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    split_ifs with h
    · exact div_nonneg (ha i h) hd.le
    · exact le_rfl
  · simp only [Finset.sum_ite_mem, Finset.univ_inter, ← Finset.sum_div, hsum]
    exact one_div_le_one_div_of_le (sq_pos_of_pos hg) (pow_le_pow_left₀ hg.le vlarge 2)
  · intro i
    have h := vari _ (inside i)
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    have vi : ⟪v, x i⟫ = ∑ j ∈ s, a j * ⟪x j, x i⟫ := by
      rw [← hv, sum_inner]
      simp only [real_inner_smul_left]
    simp only [ite_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter, div_mul_eq_mul_div,
      ← Finset.sum_div, ← vi]
    exact (le_div_iff₀ hd).mpr (by linarith only [h])

end LongTails.Proofs.SeparableLogisticDualWeights
