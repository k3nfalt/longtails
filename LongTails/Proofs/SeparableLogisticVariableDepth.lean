import LongTails.Proofs.SeparableLogisticThreeSampleModerate

namespace LongTails.Proofs.SeparableLogisticVariableDepth

noncomputable def surplus (c L : ℝ) := L-2*Real.log c-Real.log L

lemma room {c L : ℝ} (hc : 1≤c) (large : 16384≤L) (slack : 320≤surplus c L) :
    let S := surplus c L
    let D := max 16384 S
    16384≤D ∧ D≤L ∧ 2*Real.log c+Real.log D+Real.log L+240+D/256≤L := by
  intro S D
  have id : S=L-2*Real.log c-Real.log L := rfl
  have size : S≤L := by
    linarith only [id,Real.log_nonneg hc,Real.log_nonneg (by linarith only [large] : 1≤L)]
  refine ⟨le_max_left ..,max_le large size,?_⟩
  by_cases small : S≤16384
  · rw [show D=16384 from max_eq_left small]
    have h : Real.log (16384:ℝ)=14*Real.log 2 := by
      rw [show (16384:ℝ)=2^14 by norm_num,Real.log_pow];norm_num
    change 320≤S at slack
    linarith only [h,Real.log_two_lt_d9,slack,id]
  · rw [show D=S from max_eq_right (not_le.mp small).le]
    linarith only [SeparableLogisticThreeSampleModerate.logL ((not_le.mp small).le),id,(not_le.mp small).le]

end LongTails.Proofs.SeparableLogisticVariableDepth
