import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace LongTails.Proofs.SeparableLogisticPairRuns

open Real Set

noncomputable def wt (x : ℝ) : ℝ := 1 / (1 + exp x)

lemma wt_pos (x : ℝ) : 0 < wt x := by unfold wt; positivity

lemma wt_lt_one (x : ℝ) : wt x < 1 := by
  unfold wt
  rw [div_lt_one (by positivity)]
  linarith [exp_pos x]

lemma wt_anti {x y : ℝ} (h : x ≤ y) : wt y ≤ wt x := by
  unfold wt
  exact one_div_le_one_div_of_le (by positivity) (by linarith [exp_le_exp.mpr h])

lemma wt_le_exp (x : ℝ) : wt x ≤ exp (-x) := by
  unfold wt
  rw [exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (exp_pos x) (by linarith)

lemma wt_compl (x : ℝ) : 1 - wt x = wt (-x) := by
  unfold wt
  rw [exp_neg]
  have := exp_pos x
  field_simp
  ring

lemma mul_wt_le (x : ℝ) : x * wt x ≤ 1 := by
  unfold wt
  rw [mul_one_div, div_le_one (by positivity)]
  linarith [add_one_le_exp x]

lemma spread_eq (y ξ : ℝ) : wt (y - ξ) - wt (y + ξ) =
    (exp ξ - exp (-ξ)) / (exp |y| + exp (-|y|) + exp ξ + exp (-ξ)) := by
  have even : exp |y| + exp (-|y|) = exp y + exp (-y) := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
    rw [neg_neg, add_comm]
  rw [even]
  unfold wt
  rw [exp_sub, exp_add, exp_neg, exp_neg]
  have a := exp_pos y
  have b := exp_pos ξ
  field_simp
  ring

lemma exp_gate {ξ : ℝ} (h : 99/100 ≤ ξ) : 269/100 ≤ exp ξ := by
  have one := exp_one_gt_d9
  have small := add_one_le_exp (-(1/100 : ℝ))
  have split : exp (99/100 : ℝ) = exp 1 * exp (-(1/100)) := by rw [← exp_add]; norm_num
  have mono := exp_le_exp.mpr h
  nlinarith

lemma spread_lower {y ξ m : ℝ} (h : 99/100 ≤ ξ) (m0 : 0 ≤ m) (m1 : m ≤ 1)
    (hm : m * exp |y| ≤ exp ξ) : m / 5 ≤ wt (y - ξ) - wt (y + ξ) := by
  rw [spread_eq]
  have X := exp_gate h
  have inv : exp ξ * exp (-ξ) = 1 := by rw [← exp_add]; simp
  have ep := exp_pos (-ξ)
  have yp := exp_pos |y|
  have yn : exp (-|y|) ≤ exp |y| := exp_le_exp.mpr (by linarith [abs_nonneg y])
  have xn : exp (-ξ) ≤ 14/100 * exp ξ := by nlinarith
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left yn m0, mul_le_mul_of_nonneg_right m1 (exp_pos ξ).le,
    mul_le_mul_of_nonneg_right m1 ep.le]

lemma third_small {y ξ t θ r : ℝ} (h : 99/100 ≤ ξ) (th : θ ∈ Icc (65/100 : ℝ) (68/100))
    (ht : 65/100 ≤ t) (r0 : 0 ≤ r) (hr : r ≤ exp (-t - |y|)) :
    θ * r ≤ 4/5 * (wt (y - ξ) - wt (y + ξ)) := by
  rw [spread_eq]
  have X := exp_gate h
  have inv : exp ξ * exp (-ξ) = 1 := by rw [← exp_add]; simp
  have ep := exp_pos (-ξ)
  have xn : exp (-ξ) ≤ 372/1000 := by nlinarith
  have Y : 1 ≤ exp |y| := one_le_exp (abs_nonneg y)
  have yn : exp (-|y|) ≤ 1 := exp_le_one_iff.mpr (by linarith [abs_nonneg y])
  have tt : exp (-t) ≤ 527/1000 := by
    have grow : 19/10 ≤ exp t := by
      have q := quadratic_le_exp_of_nonneg (by linarith : 0 ≤ t / 4)
      have root : 1175/1000 ≤ exp (t / 4) := by nlinarith
      have power : exp t = exp (t / 4) ^ 4 := by rw [← exp_nat_mul]; congr 1; norm_num; ring
      rw [power]
      exact (by norm_num : (19/10 : ℝ) ≤ (1175/1000) ^ 4).trans
        (pow_le_pow_left₀ (by norm_num) root 4)
    rw [exp_neg, inv_le_comm₀ (exp_pos t) (by norm_num)]
    linarith
  rw [sub_eq_add_neg, exp_add] at hr
  have yy : exp |y| * exp (-|y|) = 1 := by rw [← exp_add]; simp
  have cut : r * exp |y| ≤ 527/1000 := by
    nlinarith [mul_le_mul_of_nonneg_right hr (exp_pos |y|).le]
  have S : 0 < exp |y| + exp (-|y|) + exp ξ + exp (-ξ) := by positivity
  rw [← mul_div_assoc, le_div_iff₀ S]
  have total : r * (exp |y| + exp (-|y|) + exp ξ + exp (-ξ)) ≤
      527/1000 * (2 + exp ξ + exp (-ξ)) := by
    have rs : r ≤ 527/1000 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right rs (exp_pos ξ).le, mul_le_mul_of_nonneg_right rs ep.le,
      mul_le_mul_of_nonneg_right rs (exp_pos (-|y|)).le]
  have tr : θ * (r * (exp |y| + exp (-|y|) + exp ξ + exp (-ξ))) ≤
      68/100 * (527/1000 * (2 + exp ξ + exp (-ξ))) :=
    mul_le_mul th.2 total (by positivity) (by norm_num)
  nlinarith

structure Shape (a b θ : ℝ) : Prop where
  a_mem : a ∈ Icc (99/100 : ℝ) 1
  θ_mem : θ ∈ Icc (65/100 : ℝ) (68/100)
  b_mem : b ∈ Icc θ (69/100)

lemma inward_right {a b θ y D d m : ℝ} (F : Shape a b θ) (hd : 1 ≤ d) (m0 : 0 ≤ m) (m1 : m ≤ 1)
    (hm : m * exp |y| ≤ exp (a * d)) :
    wt (y + d) - wt (y - a * d) - θ * wt (y + D - b * d) ≤ -(m / 25) := by
  have ad : 99/100 ≤ a * d := by nlinarith [F.a_mem.1]
  have S := spread_lower ad m0 m1 hm
  have order : wt (y + d) ≤ wt (y + a * d) := wt_anti (by nlinarith [F.a_mem.2])
  have pos := mul_pos (by linarith [F.θ_mem.1] : 0 < θ) (wt_pos (y + D - b * d))
  linarith

lemma inward_left {a b θ y D d m : ℝ} (F : Shape a b θ) (hd : 1 ≤ d) (m0 : 0 ≤ m) (m1 : m ≤ 1)
    (hm : m * exp |y| ≤ exp (a * d)) (D0 : 0 ≤ D) (Dy : 0 ≤ D + 2 * y) :
    m / 25 ≤ wt (y - d) - wt (y + a * d) - θ * wt (y + D + b * d) := by
  have ad : 99/100 ≤ a * d := by nlinarith [F.a_mem.1]
  have S := spread_lower ad m0 m1 hm
  have order : wt (y - a * d) ≤ wt (y - d) := wt_anti (by nlinarith [F.a_mem.2])
  have score : b * d + |y| ≤ y + D + b * d := by
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have tail : wt (y + D + b * d) ≤ exp (-(b * d) - |y|) :=
    (wt_le_exp _).trans (exp_le_exp.mpr (by linarith))
  have T := third_small (y := y) ad F.θ_mem
    (by nlinarith [F.b_mem.1, F.θ_mem.1] : 65/100 ≤ b * d) (wt_pos _).le tail
  linarith

lemma ratio_lower {a b θ y D u : ℝ} (F : Shape a b θ) (hu : |u| ≤ 1) (D6 : D ≤ 6) :
    wt (y - a * u) ≤ 1000 * wt (y + D - b * u) := by
  obtain ⟨lo, hi⟩ := abs_le.mp hu
  have gap : y + D - b * u ≤ y - a * u + 64/10 := by
    have : (a - b) * u ≤ 4/10 := by
      nlinarith [F.a_mem.1, F.a_mem.2, F.b_mem.1, F.b_mem.2, F.θ_mem.1]
    linarith
  have big : exp (64/10 : ℝ) ≤ 1000 := by
    have e := exp_one_lt_d9
    have p : exp (64/10 : ℝ) ≤ exp 1 ^ 6 * exp (4/10) := by
      rw [← exp_nat_mul, ← exp_add]; norm_num
    have q : exp (4/10 : ℝ) ≤ 5/3 := by
      have := add_one_le_exp (-(4/10 : ℝ))
      rw [exp_neg] at this
      rw [← inv_inv (exp (4/10))]
      exact (inv_le_comm₀ (inv_pos.mpr (exp_pos _)) (by norm_num)).mpr (by linarith)
    have r : exp 1 ^ 6 ≤ 2.7182818286 ^ 6 := pow_le_pow_left₀ (exp_pos _).le e.le 6
    nlinarith [exp_pos (4/10 : ℝ), pow_pos (exp_pos (1 : ℝ)) 6]
  unfold wt
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  have e : exp (y + D - b * u) ≤ exp (y - a * u) * 1000 := by
    calc
      _ ≤ exp (y - a * u + 64/10) := exp_le_exp.mpr gap
      _ = exp (y - a * u) * exp (64/10) := exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left big (exp_pos _).le
  linarith

lemma exp_decay {x : ℝ} : (x ≤ -(42/10) → exp x ≤ 16/1000) ∧ (x ≤ -(465/100) → exp x ≤ 1/100) := by
  have four : 54 ≤ exp (4 : ℝ) := by
    have e := exp_one_gt_d9
    have p : exp (4 : ℝ) = exp 1 ^ 4 := by rw [← exp_nat_mul]; norm_num
    rw [p]
    exact (by norm_num : (54 : ℝ) ≤ 2.7182818283 ^ 4).trans
      (pow_le_pow_left₀ (by norm_num) e.le 4)
  constructor <;> intro h
  · have g : 1000/16 ≤ exp (42/10 : ℝ) := by
      have q := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2/10)
      rw [show (42/10 : ℝ) = 4 + 2/10 by norm_num, exp_add]
      nlinarith
    refine (exp_le_exp.mpr h).trans ?_
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith
  · have g : 100 ≤ exp (465/100 : ℝ) := by
      have q := quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 65/100)
      rw [show (465/100 : ℝ) = 4 + 65/100 by norm_num, exp_add]
      nlinarith
    refine (exp_le_exp.mpr h).trans ?_
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith

lemma ratio_upper {a b θ y D u : ℝ} (F : Shape a b θ) (hu : |u| ≤ 1) (hD : 5 ≤ D)
    (hy : -(1/100) * D ≤ y) : wt (y + D - b * u) ≤ 3/100 * wt (y - a * u) := by
  obtain ⟨lo, hi⟩ := abs_le.mp hu
  have e1 : exp (-(y + D - b * u)) ≤ 16/1000 := by
    apply exp_decay.1
    nlinarith [F.b_mem.1, F.b_mem.2, F.θ_mem.1]
  have e2 : exp ((b - a) * u - D) ≤ 1/100 := by
    apply exp_decay.2
    nlinarith [F.a_mem.1, F.a_mem.2, F.b_mem.1, F.b_mem.2, F.θ_mem.1]
  have S := exp_pos (y + D - b * u)
  have split : exp (y - a * u) = exp (y + D - b * u) * exp ((b - a) * u - D) := by
    rw [← exp_add]; ring_nf
  have inv : exp (y + D - b * u) * exp (-(y + D - b * u)) = 1 := by rw [← exp_add]; simp
  unfold wt
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), split]
  nlinarith [mul_le_mul_of_nonneg_left e1 S.le, mul_le_mul_of_nonneg_left e2 S.le]

end LongTails.Proofs.SeparableLogisticPairRuns
