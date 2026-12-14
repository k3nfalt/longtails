import LongTails.Proofs.LogisticNeighborUpdate
import LongTails.Proofs.SeparableLogisticLiftedInverse

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real SeparableLogisticSecants
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma expansion {d : ℕ} (C : Chain d) (i : Site d) {v center : E}
    (hv : ‖v‖ ≤ 1) (hd : ⟪v,v⟫ = C.a i/C.c) (hS : 1 < ⟪center,v⟫)
    (hq : C.c*(C.B/32) ≤ C.h*C.μ i*sigmoid (-⟪center,v⟫))
    {x y : E} (hx : ‖x-center‖ ≤ 1/8) (hy : ‖y-center‖ ≤ 1/8) :
    ‖x-y‖ ≤ ‖single C i v x - single C i v y‖ := by
  have near {w : E} (hw : ‖w-center‖ ≤ 1/8) : |-⟪w,v⟫ - -⟪center,v⟫| ≤ 1/8 := by
    rw [neg_sub_neg,abs_sub_comm]
    exact (score_close hv).trans hw
  have hm := mul_pos C.h_pos (C.mu_pos i)
  obtain ⟨k,eq,kl,_⟩ := local_secant hm (near hx) (near hy)
  have eq' : C.h*C.μ i*sigmoid (-⟪x,v⟫) - C.h*C.μ i*sigmoid (-⟪y,v⟫) =
      -(k*⟪x-y,v⟫) := by
    rw [← mul_sub,eq,inner_sub_left]
    ring
  rw [single,single,add_sub_add_comm,← sub_smul,eq',neg_smul,← sub_eq_add_neg]
  have half : 1/2 ≤ 1 - sigmoid (-⟪center,v⟫) := by
    linarith only [sigmoid_monotone (show -⟪center,v⟫ ≤ 0 by linarith only [hS]),sigmoid_zero]
  have lower : 3*C.c ≤ k := by
    have high : 4096 ≤ C.B := by linarith only [C.log_min,C.b_min]
    have h := mul_le_mul hq half (by norm_num) (mul_pos hm (sigmoid_pos _)).le
    unfold SeparableLogisticSecants.slope at kl
    linarith only [kl,h,mul_le_mul_of_nonneg_left high C.c_pos.le,C.c_pos]
  rw [real_inner_self_eq_norm_sq] at hd
  have pos : 0 < ‖v‖^2 := by
    rw [hd]
    exact div_pos (by linarith only [C.norm_lower i]) C.c_pos
  have hk : 2 ≤ k*‖v‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right lower pos.le)
    rw [hd,mul_assoc,mul_div_cancel₀ _ C.c_pos.ne']
    linarith only [C.norm_lower i]
  have hk0 : 0 ≤ k := le_trans (by have := C.c_pos; positivity) lower
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real (x-y),real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith only [mul_le_mul_of_nonneg_right hk (mul_nonneg hk0 (sq_nonneg ⟪x-y,v⟫))]

end LongTails.Proofs.LogisticNeighbor
