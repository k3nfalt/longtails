import LongTails.Proofs.LogisticNeighborUpdate

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real
open scoped RealInnerProductSpace

lemma weight_lower (a b : ℝ) :
    sigmoid (-b) * sigmoid a * (b-a) ≤ sigmoid (-a) - sigmoid (-b) := by
  calc
    _ ≤ sigmoid (-b) * sigmoid a * (exp (b-a) - 1) :=
      mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (b-a)])
        (mul_nonneg (sigmoid_nonneg _) (sigmoid_nonneg _))
    _ = _ := by
      rw [mul_sub,sub_eq_add_neg b a,exp_add,mul_mul_mul_comm,
        show sigmoid (-b) * exp b = sigmoid b by simpa using sigmoid_mul_rexp_neg (-b),
        sigmoid_mul_rexp_neg,sigmoid_neg,sigmoid_neg]
      ring

lemma weight_upper (a b : ℝ) :
    sigmoid (-a) - sigmoid (-b) ≤ sigmoid (-a) * |a-b| := by
  have hp := mul_nonneg (sigmoid_nonneg (-a)) (sigmoid_nonneg b)
  have hs := mul_le_of_le_one_right (sigmoid_nonneg (-a)) (sigmoid_le_one b)
  linarith only [weight_lower b a,mul_le_mul_of_nonneg_left (neg_le_abs (a-b)) hp,
    mul_le_mul_of_nonneg_right hs (abs_nonneg (a-b))]

lemma weight_near {a f : ℝ} (h : |a-f| ≤ 1/8) :
    1/2 * sigmoid (-f) ≤ sigmoid (-a) := by
  have upper := weight_upper f a
  rw [abs_sub_comm] at upper
  linarith only [upper,mul_le_mul_of_nonneg_left h (sigmoid_nonneg (-f)),sigmoid_nonneg (-f)]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma expansion {d : ℕ} (C : Chain d) (i : Site d) {v center : E}
    (hv : ‖v‖ ≤ 1) (hd : ⟪v,v⟫ = C.a i/C.c) (hS : 1 < ⟪center,v⟫)
    (hq : C.c*(C.B/32) ≤ C.h*C.μ i*sigmoid (-⟪center,v⟫))
    {x y : E} (hx : ‖x-center‖ ≤ 1/8) (hy : ‖y-center‖ ≤ 1/8) :
    ‖x-y‖ ≤ ‖single C i v x - single C i v y‖ := by
  wlog h : ⟪y,v⟫ ≤ ⟪x,v⟫ generalizing x y
  · rw [norm_sub_rev,norm_sub_rev (single C i v x)]
    exact this hy hx (le_of_not_ge h)
  let a := ⟪y,v⟫
  let b := ⟪x,v⟫
  let t := C.h*C.μ i*sigmoid (-a) - C.h*C.μ i*sigmoid (-b)
  have gap : 0 ≤ b-a := sub_nonneg.mpr h
  have hm := mul_pos C.h_pos (C.mu_pos i)
  have half : 1/2 ≤ sigmoid a := by
    have ha : 0 ≤ a := by
      have close : |a-⟪center,v⟫| ≤ 1/8 := (score_close hv).trans hy
      linarith only [hS,(abs_le.mp close).1]
    simpa only [sigmoid_zero,one_div] using sigmoid_le ha
  have lower : 3*C.c ≤ C.h*C.μ i * (sigmoid (-b) * sigmoid a) := by
    have high : 4096 ≤ C.B := by linarith only [C.log_min,C.b_min]
    have hb := weight_near ((score_close hv).trans hx)
    apply le_trans _ (mul_le_mul_of_nonneg_left (mul_le_mul hb half (by norm_num)
      (sigmoid_nonneg _)) hm.le)
    linarith only [hq,mul_le_mul_of_nonneg_left high C.c_pos.le,C.c_pos]
  have step : 3*C.c*(b-a) ≤ t := by
    apply (mul_le_mul_of_nonneg_right lower gap).trans
    unfold t
    rw [mul_assoc (C.h*C.μ i),← mul_sub]
    exact mul_le_mul_of_nonneg_left (weight_lower a b) hm.le
  have ht : 0 ≤ t := (mul_nonneg (mul_nonneg (by norm_num) C.c_pos.le) gap).trans step
  have large : 2*(b-a) ≤ t*‖v‖^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_right step (sq_nonneg _))
    rw [← real_inner_self_eq_norm_sq,hd,show 3*C.c*(b-a)*(C.a i/C.c) =
      3*C.a i*(b-a) by field_simp [C.c_pos.ne']]
    exact mul_le_mul_of_nonneg_right (by linarith only [C.norm_lower i]) gap
  have diff : single C i v x - single C i v y = x-y-t • v := by
    unfold single t a b
    rw [sub_smul]
    abel
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [diff,norm_sub_sq_real (x-y),real_inner_smul_right,inner_sub_left,
    norm_smul,Real.norm_of_nonneg ht,mul_pow]
  change ‖x-y‖^2 ≤ ‖x-y‖^2 - 2*(t*(b-a)) + t^2*‖v‖^2
  linarith only [mul_le_mul_of_nonneg_left large ht]

end LongTails.Proofs.LogisticNeighbor
