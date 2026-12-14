import LongTails.Proofs.LogisticNeighborChain
import LongTails.Proofs.SeparableLogisticLiftedInverse
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace LongTails.Proofs.LogisticNeighbor

open Real
open scoped RealInnerProductSpace

variable {d : ℕ}

lemma Chain.log_min (C : Chain d) : 1 ≤ log C.h :=
  (le_log_iff_exp_le C.h_pos).mpr (by linarith only [C.h_min,exp_one_lt_d9])

private lemma root_exists (C : Chain d) (i : Site d) (z : ℝ)
    (lo : C.B/8 - 1 ≤ z) (hi : z ≤ C.h*C.μ i/100 + 1) :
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
  obtain ⟨y, hy, hy', he⟩ := root_exists C i z (by linarith only [lo]) (by linarith only [hi])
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

def branch (C : Chain d) (i : Site d) (v x y : E) : Prop :=
  1 < ⟪y,v⟫ ∧ ⟪y,v⟫ < log C.h ∧ single C i v y = x

def undo (C : Chain d) (i : Site d) (v x : E) : E := by
  classical
  exact if h : ∃ y, branch C i v x y then h.choose else x

lemma undo_branch (C : Chain d) (i : Site d) {v x : E} (hd : ⟪v,v⟫ = C.a i / C.c)
    (lo : C.B/8 - 1 ≤ ⟪x,v⟫) (hi : ⟪x,v⟫ ≤ C.h*C.μ i/100 + 1) :
    branch C i v x (undo C i v x) := by
  obtain ⟨y,hy,hy',eq⟩ := root_exists C i ⟪x,v⟫ lo hi
  let r := C.h*C.μ i*sigmoid (-y)
  have score : ⟪x-r • v,v⟫ = y := by
    rw [inner_sub_left,real_inner_smul_left,hd,eq]
    unfold r
    ring
  have hex : ∃ w, branch C i v x w := by
    refine ⟨x-r • v,?_⟩
    unfold branch single
    rw [score]
    exact ⟨hy,hy',sub_add_cancel _ _⟩
  unfold undo
  rw [dite_eq_left hex]
  exact hex.choose_spec

lemma single_score (C : Chain d) (i : Site d) {v x : E} (hd : ⟪v,v⟫ = C.a i / C.c) :
    ⟪single C i v x,v⟫ = ⟪x,v⟫ + C.h*C.μ i*sigmoid (-⟪x,v⟫) * (C.a i / C.c) := by
  rw [single,inner_add_left,real_inner_smul_left,hd]

open SeparableLogisticSecants

private lemma large_secant (C : Chain d) (i : Site d) {v x x' y y' : E}
    (hd : ⟪v,v⟫ = C.a i / C.c) (lo : C.B/8 - 1 ≤ ⟪x,v⟫)
    (lo' : C.B/8 - 1 ≤ ⟪x',v⟫) (b : branch C i v x y) (b' : branch C i v x' y') :
    ∃ k : ℝ, 0 ≤ k ∧ 2 ≤ k*‖v‖^2 ∧ x-x' = (y-y')-(k*⟪y-y',v⟫) • v := by
  obtain ⟨z,hz,hz',eq⟩ := secant (-⟪y,v⟫) (-⟪y',v⟫)
  let m := C.h*C.μ i
  have hm : 0 < m := mul_pos C.h_pos (C.mu_pos i)
  have ha : 0 ≤ C.a i/C.c := div_nonneg (by linarith only [C.norm_lower i]) C.c_pos.le
  have score {a w : E} (b : branch C i v a w) (l : C.B/8 - 1 ≤ ⟪a,v⟫)
      (t : -⟪w,v⟫ ≤ z) : 4 ≤ m * sigmoid z * (C.a i/C.c) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sigmoid_monotone t) hm.le) ha)
    rw [← b.2.2,single_score C i hd] at l
    unfold m
    linarith only [l,b.2.1,C.b_min,C.log_min]
  have four : 4 ≤ m * sigmoid z * (C.a i/C.c) :=
    (min_le_iff.mp hz).elim (score b lo) (score b' lo')
  have half : 1/2 ≤ 1-sigmoid z := by
    have le : z ≤ 0 := hz'.trans (max_le (by linarith only [b.1]) (by linarith only [b'.1]))
    linarith only [sigmoid_monotone le, sigmoid_zero]
  refine ⟨m * slope z, (mul_pos hm (positive z)).le, ?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq,hd,SeparableLogisticSecants.slope]
    nlinarith only [mul_le_mul four half (by norm_num) (by linarith only [four])]
  · have he : m*sigmoid (-⟪y,v⟫) - m*sigmoid (-⟪y',v⟫) =
        -(m*slope z*⟪y-y',v⟫) := by
      rw [← mul_sub,eq,inner_sub_left]
      ring
    rw [← b.2.2,← b'.2.2,single,single,add_sub_add_comm,← sub_smul,he,neg_smul,← sub_eq_add_neg]

lemma branch_lip (C : Chain d) (i : Site d) {v x x' y y' : E}
    (hd : ⟪v,v⟫ = C.a i / C.c) (lo : C.B/8 - 1 ≤ ⟪x,v⟫)
    (lo' : C.B/8 - 1 ≤ ⟪x',v⟫) (b : branch C i v x y) (b' : branch C i v x' y') :
    ‖y-y'‖ ≤ ‖x-x'‖ := by
  obtain ⟨k,hk,hk',eq⟩ := large_secant C i hd lo lo' b b'
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [eq,norm_sub_sq_real (y-y'),real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  nlinarith only [mul_nonneg (mul_nonneg hk (sub_nonneg.mpr hk')) (sq_nonneg ⟪y-y',v⟫)]

lemma score_close {x y v : E} (hv : ‖v‖ ≤ 1) : |⟪x,v⟫-⟪y,v⟫| ≤ ‖x-y‖ := by
  rw [← inner_sub_left]
  exact (abs_real_inner_le_norm ..).trans (mul_le_of_le_one_right (norm_nonneg _) hv)

lemma inverse_at_move (C : Chain d) (i : Site d) {v x y : E} {q : ℝ} {f f' : Site d → ℝ}
    (M : Move C i q f f') (hv : ‖v‖ ≤ 1) (hd : ⟪v,v⟫ = C.a i / C.c)
    (hx : ⟪x,v⟫ = f i) (hy : ⟪y,v⟫ = f' i) (hu : y + (C.c*q) • v = x) :
    undo C i v x = y ∧
    (∀ z, ‖z-x‖ ≤ 1 → single C i v (undo C i v z) = z) ∧
    (∀ z w, ‖z-x‖ ≤ 1 → ‖w-x‖ ≤ 1 → ‖undo C i v z - undo C i v w‖ ≤ ‖z-w‖) := by
  have eq : branch C i v x y := by
    unfold branch single
    rw [hy]
    refine ⟨M.score.1,M.score.2,?_⟩
    rwa [M.coeff,← mul_assoc,mul_div_cancel₀ _ C.c_pos.ne'] at hu
  have near (z : E) (hz : ‖z-x‖ ≤ 1) :
      C.B/8-1 ≤ ⟪z,v⟫ ∧ branch C i v z (undo C i v z) := by
    have h := abs_le.mp ((score_close hv).trans hz)
    have lo : C.B/8-1 ≤ ⟪z,v⟫ := by linarith only [h.1,hx,M.before.1]
    exact ⟨lo, undo_branch C i hd lo (by linarith only [h.2,hx,M.before.2])⟩
  refine ⟨?_, fun z hz => (near z hz).2.2.2, fun z w hz hw =>
    branch_lip C i hd (near z hz).1 (near w hw).1 (near z hz).2 (near w hw).2⟩
  obtain ⟨l,b⟩ := near x (by simp)
  have h := branch_lip C i hd l l b eq
  rw [sub_self, norm_zero] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))

end LongTails.Proofs.LogisticNeighbor
