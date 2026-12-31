import LongTails.Proofs.PowerMarginBand

open Real

namespace LongTails.Proofs.PowerMarginBand

open PowerMarginMellin PowerMarginResponse PowerMarginLogit PowerMarginSpline

variable {s w b : ℝ}

lemma slope_size (hs : 0 ≤ s) (t : ℝ) : |slope s t| ≤ 3 := by
  rw [PowerMarginMellin.slope,abs_mul,abs_of_pos (exp_pos _),exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  have := mul_nonneg hs (sq_nonneg t)
  rw [abs_le]
  constructor <;> linarith [add_one_le_exp (s*t^2)]

lemma fourth {z : ℝ} (hz : 0 ≤ z) : (1+z)^2 ≤ 4*exp z := by
  have hh := add_one_le_exp (z/2)
  have h := pow_le_pow_left₀ (by positivity : 0 ≤ 1+z) (show 1+z ≤ 2*exp (z/2) by linarith) 2
  rwa [mul_pow,show (2:ℝ)^2 = 4 by norm_num,sq (exp _),← exp_add,add_halves] at h

lemma bend_axis (hs : 0 ≤ s) (t : ℝ) : |t*bend s t| ≤ 40 := by
  rw [bend,←mul_assoc,abs_mul,abs_of_pos (exp_pos _),exp_neg,←div_eq_mul_inv,
    div_le_iff₀ (exp_pos _)]
  have hz := mul_nonneg hs (sq_nonneg t)
  have hh := fourth hz
  rw [abs_le]
  constructor <;> linarith [sq_nonneg (s*t^2)]

lemma bend_size (hs : 0 ≤ s) (t : ℝ) : |bend s t| ≤ 40+6*s+4*s^2 := by
  rcases le_total 1 |t| with ht|ht
  · have hh := bend_axis hs t
    rw [abs_mul] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) ht).trans (hh.trans (by linarith [sq_nonneg s]))
  rw [bend,abs_mul,abs_of_pos (exp_pos _)]
  refine (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr (by
    exact neg_nonpos.mpr (by positivity)))).trans ?_
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul (4*s^2),abs_pow,abs_of_nonneg (by positivity : 0 ≤ 4*s^2),
    neg_mul,abs_neg,abs_of_nonneg (by positivity : 0 ≤ 6*s)]
  linarith [mul_le_of_le_one_right (show 0 ≤ 6*s by positivity) ht,
    mul_le_of_le_one_right (show 0 ≤ 4*s^2 by positivity) (pow_le_one₀ (abs_nonneg t) ht (n:=3))]

noncomputable def drag (m : Model) (t : ℝ) := clip (arg m t)

noncomputable def push (m : Model) (t : ℝ) := 2*(grade m 1 t*bit m 1 t)

lemma drag_diff (m : Model) (t : ℝ) : HasDerivAt (drag m) (push m t) t := by
  have he : drag m = fun x => 2*bit m 1 x - 1 := by
    funext x; unfold drag bit chance; ring
  rw [he]
  exact ((bit_diff m (by norm_num : |(1:ℝ)|=1) t).const_mul 2).sub_const 1

lemma drag_times (m : Model) (hs : 0 ≤ s) (t : ℝ) :
    |drag m t*bend s t| ≤ 40*mag m t := by
  rw [abs_mul,drag]
  refine (mul_le_mul_of_nonneg_right (size _) (abs_nonneg _)).trans ?_
  rw [arg_eq,abs_mul,abs_of_pos (hp m t),mul_right_comm,← abs_mul]
  exact mul_le_mul_of_nonneg_right (bend_axis hs _) (hp _ _).le

lemma push_size (m : Model) (t : ℝ) : |push m t| ≤ 12*mag m t := by
  have h := possible (by norm_num : |(1:ℝ)|=1) (arg m t)
  rw [push,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hh : |bit m 1 t| ≤ 1 := abs_le.mpr ⟨le_trans (by norm_num) h.1,h.2.trans (by norm_num)⟩
  have hg := (mul_le_of_le_one_right (abs_nonneg _) hh).trans
    (grade_bound m (by norm_num : |(1:ℝ)|=1) t)
  linarith

end LongTails.Proofs.PowerMarginBand
