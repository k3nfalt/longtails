import LongTails.Proofs.LogisticNeighborUpdate
import LongTails.Proofs.LogisticNeighborHelper

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open scoped RealInnerProductSpace
open SeparableLogisticIncidence

variable {d : ℕ} {C : Chain d} {f g : Site d → ℝ} {i : Site d} {q β : ℝ}

structure Front (C : Chain d) (f : Site d → ℝ) where
  origin : Space (Site d)
  point : Space (Site d)
  small : ‖origin‖ ≤ C.h/3
  positive : ∀ i, 0 ≤ ⟪origin,v C i⟫
  height : C.h ≤ ⟪witness C,origin⟫
  dot : (C.h/4)*(C.h/4) ≤ ⟪point,origin⟫
  size : ‖point‖ ≤ C.h/3 + (3/C.s)*C.potential f
  scores : ∀ i, ⟪point,v C i⟫ = f i

namespace Front

lemma start (C : Chain d) (f : Site d → ℝ) (pos : ∀ i, 0 < f i)
    (finish : ∀ i, f i < C.B) : ∃ P : Front C f, P.origin = P.point := by
  let x := lift C f (C.h/4)
  have small : ‖x‖ ≤ C.h/3 := by
    apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg C.h_pos.le (by norm_num))).mp
    rw [show x = lift C f (C.h/4) from rfl, lift,
      length_calibrator _ (div_pos C.s_pos C.c_pos) (fun i => (C.pos i).le)]
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (pos i).le (finish i).le 2) (C.pos i).le
    rw [← Finset.sum_mul,C.sum,one_mul] at h
    have b : (∑ i,C.π i * f i ^ 2)/(C.s/C.c) ≤ (C.h/1000)^2 := by
      rw [div_div_eq_mul_div,div_le_iff₀ C.s_pos]
      exact (mul_le_mul_of_nonneg_right h C.c_pos.le).trans C.small_end
    linarith only [b,sq_nonneg C.h]
  have hp : 0 ≤ C.potential f := Finset.sum_nonneg fun j _ =>
    mul_nonneg (C.pos j).le (pos j).le
  refine ⟨⟨x,x,small,fun i => (pos i).le.trans_eq (lift_score C f (C.h/4) i).symm,
    ?_,lift_inner C (fun i => (pos i).le) (fun i => (pos i).le) _ _,
    small.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg (by norm_num) C.s_pos.le) hp)),
    lift_score C f (C.h/4)⟩,rfl⟩
  exact (show C.h ≤ 4*(C.h/4) by linarith).trans
    (lift_inner C (fun _ => zero_le_one) (fun i => (pos i).le) 4 (C.h/4))

variable (P : Front C f)

lemma extend (M : Move C i q f g) :
    ∃ R : Front C g, R.origin=P.origin ∧ R.point=P.point+(C.c*q) • v C i := by
  have hq : 0 ≤ q := (div_nonneg C.b_pos.le (by norm_num)).trans M.lower
  have h := mul_nonneg C.c_pos.le hq
  refine ⟨⟨P.origin,P.point+(C.c*q) • v C i,P.small,P.positive,P.height,?_,?_,?_⟩,rfl,rfl⟩
  · rw [inner_add_left,real_inner_smul_left,real_inner_comm P.origin (v C i)]
    exact le_add_of_le_of_nonneg P.dot (mul_nonneg h (P.positive i))
  · apply (norm_add_le _ _).trans
    rw [norm_smul,Real.norm_of_nonneg h]
    have u := (mul_le_of_le_one_right h (row_norm C i)).trans
      (mul_le_mul_of_nonneg_right C.c_le hq)
    have t := P.size
    rw [M.total,mul_add,show 3/C.s*(C.s*q)=3*q by field_simp [C.s_pos.ne']]
    linarith only [t,u]
  · intro j
    rw [inner_add_left,P.scores,real_inner_smul_left,gram,M.update]
    field_simp [C.c_pos.ne']

lemma norm_le (bound : C.potential f ≤ 2*C.D) : ‖P.point‖ ≤ C.h^2/100 := by
  apply P.size.trans
  have h := mul_le_mul_of_nonneg_left bound (div_nonneg (by norm_num : (0:ℝ) ≤ 3) C.s_pos.le)
  have u : 3/C.s*(2*C.D) ≤ C.h^2/10^8 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ C.s_pos,C.d_eq]
    linarith only [mul_le_mul_of_nonneg_left C.s_min C.h_pos.le,C.h_pos]
  nlinarith only [u,h,C.h_min]

lemma helper_norm (hb : 19/20 ≤ β) (z : Space (Site d))
    (hz : ‖z - P.origin‖ ≤ 1/8) : ‖helper C β z‖ ≤ 1 := by
  have hp : 0 < β := by linarith only [hb]
  have zl : ‖z‖ ≤ C.h/3 + 1/8 := by
    linarith only [norm_sub_norm_le z P.origin,hz,P.small]
  rw [helper,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hp.le),← div_eq_inv_mul,
    div_le_iff₀ hp,one_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_of_nonneg (div_nonneg (by norm_num) C.h_pos.le),div_mul_eq_mul_div]
  have hu : 2*‖z‖/C.h ≤ 3/4 := (div_le_iff₀ C.h_pos).mpr (by linarith only [zl,C.h_min])
  linarith only [hu,mean_bound C,hb]

lemma helper_score (hb : 19/20 ≤ β) {z : Space (Site d)} (hz : ‖z-P.origin‖ ≤ 1/8)
    (w : Space (Site d)) {q : ℝ}
    (h : q*β+⟪w,mean C⟫ ≤ 2/C.h*(⟪w,P.origin⟫-‖w‖/8)) :
    q ≤ ⟪w,helper C β z⟫ := by
  have hp : 0 < β := by linarith only [hb]
  have close : ⟪w,P.origin⟫-‖w‖/8 ≤ ⟪w,z⟫ := by
    have le := (real_inner_le_norm w (P.origin-z)).trans
      (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).le.trans hz) (norm_nonneg w))
    rw [inner_sub_right] at le
    linarith only [le]
  rw [helper,real_inner_smul_right,inner_sub_right,real_inner_smul_right,le_inv_mul_iff₀ hp]
  linarith only [h,mul_le_mul_of_nonneg_left close (div_nonneg (by norm_num : (0:ℝ) ≤ 2) C.h_pos.le)]

lemma helper_quiet (hb : 19/20 ≤ β) (hb' : β ≤ 1)
    (bound : C.potential f ≤ 2*C.D) (pos : ∀ i, 0 < f i)
    (y z : Space (Site d)) (hy : ‖y-P.point‖ ≤ 1/8)
    (hz : ‖z-P.origin‖ ≤ 1/8) : C.h/16 ≤ ⟪y,helper C β z⟫ := by
  have hm : ⟪P.point,mean C⟫ ≤ 2*C.D := by
    rw [mean,inner_sum]
    apply le_trans _ bound
    apply Finset.sum_le_sum
    intro i _
    rw [real_inner_smul_right,P.scores]
    exact mul_le_mul_of_nonneg_right (C.hi i) (pos i).le
  have hi : C.h/10 ≤ ⟪P.point,helper C β z⟫ := by
    apply P.helper_score hb hz
    rw [div_mul_eq_mul_div (2:ℝ),le_div_iff₀ C.h_pos]
    have h : C.h/10*β+⟪P.point,mean C⟫ ≤ C.h/10+2*(C.h/10^9) := by
      rw [← C.d_eq]
      exact add_le_add (mul_le_of_le_one_right (by have := C.h_pos; positivity) hb') hm
    linarith only [P.dot,P.norm_le bound,mul_le_mul_of_nonneg_right h C.h_pos.le,sq_nonneg C.h]
  have close := score_close (P.helper_norm hb z hz) (x := y) (y := P.point)
  linarith only [hi,(abs_le.mp (close.trans hy)).1,C.h_min]

lemma witness_helper (hb : 19/20 ≤ β) (hb' : β ≤ 1) (z : Space (Site d))
    (hz : ‖z - P.origin‖ ≤ 1/8) : 1 ≤ ⟪witness C,helper C β z⟫ := by
  have hnorm : ‖witness C‖ ≤ C.h := by
    apply (sq_le_sq₀ (norm_nonneg _) C.h_pos.le).mp
    have h4 := (div_le_iff₀ C.s_pos).mpr (show 4 ≤ 4*C.h*C.s by nlinarith only [C.s_min])
    nlinarith only [witness_room C,h4,C.h_min]
  apply P.helper_score hb hz
  rw [div_mul_eq_mul_div (2:ℝ),le_div_iff₀ C.h_pos]
  linarith only [P.height,hnorm,C.h_pos,mul_le_mul_of_nonneg_right (witness_mean C) C.h_pos.le,
    mul_le_mul_of_nonneg_right hb' C.h_pos.le]

end Front

end LongTails.Proofs.LogisticNeighbor
