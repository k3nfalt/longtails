import LongTails.Proofs.SeparableLogisticBoxInverse

open LongTails.Proofs.SeparableLogisticBoxInverse
open LongTails.Proofs.SeparableLogisticFiring

namespace LongTails.Proofs.SeparableLogisticGramInverse

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def off (K : ι → ι → ℝ) (q : ι → ℝ) (i : ι) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, K i j*q j

lemma sigmoid_close {e x y : ℝ} (hx : e ≤ x) (hy : e ≤ y) :
    |Real.sigmoid (-x)-Real.sigmoid (-y)| ≤ Real.exp (-e)*|x-y| := by
  wlog o : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]; exact this hy hx (by linarith)
  have px := Real.exp_pos x
  have py := Real.exp_pos y
  have mono := Real.exp_le_exp.mpr o
  have eq : Real.sigmoid (-x)-Real.sigmoid (-y)=
      (Real.exp y-Real.exp x)/((1+Real.exp x)*(1+Real.exp y)) := by
    rw [Real.sigmoid_def,Real.sigmoid_def,neg_neg,neg_neg]; field_simp; ring
  rw [eq,abs_of_nonneg (div_nonneg (by linarith) (by positivity)),abs_sub_comm,
    abs_of_nonneg (by linarith : 0 ≤ y-x)]
  calc
    _ ≤ (Real.exp y-Real.exp x)/(Real.exp x*Real.exp y) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity) (by nlinarith)
    _ = Real.exp (-x)*(1-Real.exp (-(y-x))) := by
      rw [show -(y-x)=x-y by ring,Real.exp_sub,Real.exp_neg]; field_simp
    _ ≤ Real.exp (-x)*(y-x) := mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-(y-x))]) (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by linarith)

lemma log_close {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |Real.log a-Real.log b| ≤ |a-b|/m := by
  wlog o : a ≤ b generalizing a b
  · rw [abs_sub_comm,abs_sub_comm a]; exact this hb ha (by linarith)
  have a0 := hm.trans_le ha
  have b0 := hm.trans_le hb
  rw [abs_sub_comm,abs_of_nonneg (by linarith [Real.log_le_log a0 o]),abs_sub_comm,
    abs_of_nonneg (by linarith : 0 ≤ b-a),← Real.log_div b0.ne' a0.ne']
  calc
    _ ≤ b/a-1 := Real.log_le_sub_one_of_pos (div_pos b0 a0)
    _ = (b-a)/a := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by linarith) hm ha

lemma odds_close {m q r : ℝ} (hq : 16 ≤ q) (hr : 16 ≤ r) (qm : q ≤ m/2) (rm : r ≤ m/2) :
    |odds (q/m)-odds (r/m)| ≤ |q-r|/8 := by
  have m0 : 0 < m := by linarith
  have e (t : ℝ) (h : 16 ≤ t) (tm : t ≤ m/2) : odds (t/m)=Real.log (m-t)-Real.log t := by
    unfold odds
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    have : t ≠ 0 := by linarith
    field_simp
  rw [e q hq qm,e r hr rm]
  have h₁ := log_close (by norm_num : (0:ℝ)<16) (show 16 ≤ m-q by linarith) (show 16 ≤ m-r by linarith)
  have h₂ := log_close (by norm_num : (0:ℝ)<16) hq hr
  rw [show m-q-(m-r)=-(q-r) by ring,abs_neg] at h₁
  rw [show Real.log (m-q)-Real.log q-(Real.log (m-r)-Real.log r)=
    (Real.log (m-q)-Real.log (m-r))-(Real.log q-Real.log r) by ring]
  exact (abs_sub _ _).trans (by linarith)

lemma off_lower (K : ι → ι → ℝ) (q : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hq : ∀ j, 0 ≤ q j) (i j : ι) (h : j ≠ i) : K i j*q j ≤ off K q i := by
  exact Finset.single_le_sum (fun k _ => mul_nonneg (hK i k) (hq k)) (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)

lemma off_upper (K : ι → ι → ℝ) (q : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (i : ι) {d : ℝ} (hq : ∀ j ≠ i, q j ≤ d) :
    off K q i ≤ (∑ j ∈ Finset.univ.erase i,K i j)*d := by
  rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k hk =>
    mul_le_mul_of_nonneg_left (hq k (Finset.mem_erase.mp hk).1) (hK i k)

lemma off_close (K : ι → ι → ℝ) (q r : ι → ℝ) (hK : ∀ i j, 0 ≤ K i j) (i : ι) {d : ℝ}
    (h : ∀ j ≠ i, |q j-r j| ≤ d) :
    |off K q i-off K r i| ≤ (∑ j ∈ Finset.univ.erase i,K i j)*d := by
  unfold off
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => ?_)
  rw [← mul_sub,abs_mul,abs_of_nonneg (hK i j)]
  exact mul_le_mul_of_nonneg_left (h j (Finset.mem_erase.mp hj).1) (hK i j)

end LongTails.Proofs.SeparableLogisticGramInverse
