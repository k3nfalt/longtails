import LongTails.Proofs.LogisticNeighborOrbit

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open SeparableLogisticIncidence

variable {d : ℕ} {β : ℝ}

def mean (C : Chain d) := ∑ i, C.μ i • v C i

def helper (C : Chain d) (β : ℝ) (z : Space (Site d)) :=
  β⁻¹ • ((2/C.h) • z - mean C)

lemma initial (C : Chain d) (hb : 19/20 ≤ β) (z : Space (Site d)) :
    (C.h/2) • (mean C + β • helper C β z) = z := by
  have hp : 0 < β := by linarith only [hb]
  rw [helper,smul_inv_smul₀ hp.ne',add_sub_cancel,smul_smul,
    show C.h/2*(2/C.h)=1 by field_simp [C.h_pos.ne'],one_smul]

lemma mean_bound (C : Chain d) : ‖mean C‖ ≤ 1/32 := by
  apply (norm_sum_le _ _).trans
  refine (Finset.sum_le_sum (fun i _ => ?_)).trans C.total
  rw [norm_smul,Real.norm_of_nonneg (C.mu_pos i).le]
  exact mul_le_of_le_one_right (C.mu_pos i).le (row_norm _ _)

lemma helper_lip (C : Chain d) (hb : 19/20 ≤ β) (z w : Space (Site d)) :
    ‖helper C β z - helper C β w‖ ≤ 4/C.h * ‖z-w‖ := by
  have hp : 0 < β := by linarith only [hb]
  rw [helper,helper,← smul_sub,sub_sub_sub_cancel_right,
     ← smul_sub,smul_smul,norm_smul,Real.norm_of_nonneg
        (mul_nonneg (inv_nonneg.mpr hp.le) (div_nonneg (by norm_num) C.h_pos.le))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  field_simp [C.h_pos.ne',C.h_pos]
  linarith only [hb]

def witness (C : Chain d) := lift C (fun _ => 1) 4

lemma witness_norm (C : Chain d) : ‖witness C‖^2 = C.c/C.s + 16 := by
  rw [witness,lift,length_calibrator _ (div_pos C.s_pos C.c_pos) (fun i => (C.pos i).le)]
  simp only [one_pow,mul_one,C.sum,one_div,inv_div]
  norm_num

lemma witness_room (C : Chain d) : ‖witness C‖^2 + 1 ≤ 4/C.s := by
  rw [witness_norm]
  have h : 17 ≤ (4-C.c)/C.s := (le_div_iff₀ C.s_pos).mpr (by linarith only [C.s_le,C.c_le])
  rw [sub_div] at h
  linarith only [h]

lemma witness_score (C : Chain d) (i : Site d) : ⟪witness C,v C i⟫ = 1 := lift_score _ _ _ _

lemma witness_mean (C : Chain d) : ⟪witness C,mean C⟫ ≤ 1/32 := by
  simp only [mean,inner_sum,real_inner_smul_right,witness_score,mul_one]
  exact C.total

end LongTails.Proofs.LogisticNeighbor
