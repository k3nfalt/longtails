import LongTails.Proofs.LogisticNeighborChain
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma Chain.log_min (C : Chain d) : 1 ≤ log C.h :=
  (le_log_iff_exp_le C.h_pos).mpr (by linarith only [C.h_min,exp_one_lt_d9])

private lemma root_exists (C : Chain d) (i : Site d) (z : ℝ)
    (lo : C.B/8 ≤ z) (hi : z ≤ C.h*C.μ i/100) :
    ∃ y : ℝ, 1 < y ∧ y < log C.h ∧ z = y + C.a i * (C.h*C.μ i/C.c * sigmoid (-y)) := by
  let k := C.a i * (C.h*C.μ i/C.c)
  have hm := mul_pos C.h_pos (C.mu_pos i)
  have kl : (3/10)*(C.h*C.μ i) ≤ k := by
    unfold k
    rw [← mul_div_assoc,le_div_iff₀ C.c_pos]
    exact (mul_le_mul_of_nonneg_left (C.c_le) (by positivity : 0 ≤ 3/10 * (C.h*C.μ i))).trans
      (by linarith only [mul_le_mul_of_nonneg_right (C.norm_lower i) hm.le])
  have kp : 0 < k := lt_of_lt_of_le (by positivity) kl
  have ku : k ≤ C.h := by
    unfold k
    rw [← mul_div_assoc,div_le_iff₀ C.c_pos]
    exact (mul_le_mul (C.norm_upper i) (mul_le_of_le_one_right C.h_pos.le (C.mu_le i))
      hm.le C.c_pos.le).trans_eq (mul_comm ..)
  let f := fun y : ℝ => y + k * sigmoid (-y)
  have cont : Continuous f := continuous_id.add (continuous_const.mul
    (continuous_sigmoid.comp continuous_id.neg))
  have left : z < f 1 := by
    have h₁ : 1/4 ≤ sigmoid (-1) := by
      rw [sigmoid_def, neg_neg, ← one_div, one_div_le_one_div (by norm_num) (by positivity)]
      linarith only [exp_one_lt_d9]
    unfold f
    linarith only [hi,hm,kl,mul_le_mul_of_nonneg_left h₁ kp.le]
  have right : f (log C.h) < z := by
    have h₁ : k * sigmoid (-(log C.h)) ≤ 1 := by
      rw [sigmoid_def,neg_neg, exp_log C.h_pos,← div_eq_mul_inv,div_le_one (by have := C.h_pos; positivity)]
      linarith only [ku]
    unfold f
    linarith only [h₁, C.b_min, C.log_min, lo]
  obtain ⟨y, hy, he⟩ := intermediate_value_Ioo' C.log_min cont.continuousOn
    (show z ∈ Set.Ioo (f (log C.h)) (f 1) from ⟨right,left⟩)
  exact ⟨y,hy.1,hy.2,by simpa only [f,k,mul_assoc] using he.symm⟩

lemma scalar_exists (C : Chain d) (i : Site d) (z : ℝ) (lo : C.B/8 ≤ z)
    (hi : z ≤ C.h*C.μ i/100) :
    ∃ y q : ℝ, 1 < y ∧ y < Real.log C.h ∧ q = C.h*C.μ i/C.c * Real.sigmoid (-y) ∧
      z = y+C.a i*q ∧ z/4 ≤ q ∧ q ≤ z/(9/10) := by
  obtain ⟨y, hy, hy', he⟩ := root_exists C i z lo hi
  let q := C.h*C.μ i/C.c * sigmoid (-y)
  have hq : 0 < q := mul_pos (div_pos (mul_pos C.h_pos (C.mu_pos i)) C.c_pos) (sigmoid_pos _)
  change z = y + C.a i * q at he
  refine ⟨y,q,hy,hy',rfl,he,?_,?_⟩
  · have ha := mul_le_mul_of_nonneg_right ((C.norm_upper i).trans C.c_le) hq.le
    linarith only [ha,he,hy,hy',lo,C.b_min]
  · rw [le_div_iff₀ (by norm_num : (0:ℝ) < 9/10)]
    linarith only [hy,he,mul_le_mul_of_nonneg_right (C.norm_lower i) hq.le]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def single (C : Chain d) (i : Site d) (v y : E) :=
  y + (C.h*C.μ i*sigmoid (-⟪y,v⟫)) • v

lemma score_close {x y v : E} (hv : ‖v‖ ≤ 1) : |⟪x,v⟫-⟪y,v⟫| ≤ ‖x-y‖ := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

end LongTails.Proofs.LogisticNeighbor
