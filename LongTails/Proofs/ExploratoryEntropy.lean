import LongTails.Proofs.ExploratoryPool

open Matrix LongTails.Setups.AdaptiveNormMixture LongTails.Algorithms.ExploratoryAcceleration

namespace LongTails.Proofs.ExploratoryAcceleration

lemma entropy_sq {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y) ^ 2 ≤ x - y + y * (Real.log y - Real.log x) := by
  have a := Real.sqrt_pos.mpr hx
  have b := Real.sqrt_pos.mpr hy
  have h := Real.log_le_sub_one_of_pos (div_pos a b)
  rw [Real.log_div a.ne' b.ne', Real.log_sqrt hx.le, Real.log_sqrt hy.le] at h
  have ht := mul_le_mul_of_nonneg_left h hy.le
  rw [mul_sub y (Real.sqrt x / _), ← mul_div_assoc y (Real.sqrt x),
    show y * Real.sqrt x / Real.sqrt y = Real.sqrt x * Real.sqrt y by
      rw [div_eq_iff b.ne', mul_assoc, ← sq, Real.sq_sqrt hy.le, mul_comm]] at ht
  nlinarith only [ht, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le]

lemma young {a b c d : ℝ} (hc : 0 < c) (h : b ^ 2 ≤ c * d) :
    2 * a * b ≤ c * a ^ 2 + d := by
  apply le_of_mul_le_mul_left _ hc
  linarith [sq_nonneg (c * a - b)]

lemma entropy_move {x y t q v : ℝ} (hx : 0 < x) (hy : 0 < y) (ht : 0 < t)
    (hq : 0 ≤ q) (hv : v ^ 2 ≤ t * q) (a : ℝ) :
    2 * a * (x - y) * v ≤ t * (x - y + y * (Real.log y - Real.log x)) +
      2 * a ^ 2 * q * (x + y) := by
  let r := Real.sqrt x
  let s := Real.sqrt y
  have hr : r ^ 2 = x := Real.sq_sqrt hx.le
  have hs : s ^ 2 = y := Real.sq_sqrt hy.le
  have hu : (r + s) ^ 2 ≤ 2 * (x + y) := by nlinarith [sq_nonneg (r - s)]
  have h : (a * v * (r + s)) ^ 2 ≤ t * (2 * a ^ 2 * q * (x + y)) := by
    rw [mul_pow, mul_pow, mul_assoc]
    have hh := mul_le_mul hv hu (sq_nonneg _) (mul_nonneg ht.le hq)
    linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg a)]
  rw [show 2 * a * (x - y) * v = 2 * (r - s) * (a * v * (r + s)) by
    rw [← hr, ← hs]; ring]
  exact (young ht h).trans (add_le_add_left (mul_le_mul_of_nonneg_left (entropy_sq hx hy) ht.le) _)

variable {p : Public} {W : ℝ} {m : Fin p.k → ℝ}

lemma scaled_secant (hW : 0 < W) (hm : ∀ i, 0 < m i) (S : Vec p.d) {q : ℝ}
    (i : Fin p.k) (h : W * dual (p.H i) S ^ 2 ≤ m i ^ 2 * q) :
    (radius p W m i * dual (p.H i) S) ^ 2 ≤ reg p W i * q := by
  rw [mul_pow, radius, reg, div_pow, mul_pow, div_mul_eq_mul_div, div_mul_eq_mul_div,
    div_le_div_iff₀ (mul_pos (sq_pos_of_pos (factor_pos i)) (sq_pos_of_pos (hm i)))
      (sq_pos_of_pos (factor_pos i))]
  linarith [mul_le_mul_of_nonneg_left h (mul_nonneg hW.le (sq_nonneg (factor p i)))]

lemma arm_move (hW : 0 < W) (hm : ∀ i, 0 < m i) (G H S : Vec p.d) {q : ℝ}
    (i : Fin p.k) (h : W * dual (p.H i) S ^ 2 ≤ m i ^ 2 * q) {a : ℝ} (ha : 0 < a) :
    2 * a * radius p W m i * (S ⬝ᵥ (arm p W m G i - arm p W m H i)) ≤
      value p W m G i - value p W m H i -
        radius p W m i * ((G - H) ⬝ᵥ arm p W m H i) + 4 * a ^ 2 * q := by
  let v := arm p W m G i - arm p W m H i
  have hh := arm_gap hW m G i (arm_opt p W m H i).1
  have hu := scaled_secant hW hm S i h
  have h1 : (a * radius p W m i * dual (p.H i) S) ^ 2 ≤
      reg p W i / 4 * (4 * a ^ 2 * q) := by
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg a)]
  have h2 := young (a := (p.H i).N v) (div_pos (reg_pos hW i) (by norm_num)) h1
  have h3 := mul_le_mul_of_nonneg_left (dot_le_dual (p.H i) S v)
    (mul_nonneg ha.le (radius_pos hW hm i).le)
  unfold v at *
  rw [sub_dotProduct]
  unfold value score at *
  linarith

lemma prob_move (hW : 0 < W) (hm : ∀ i, 0 < m i) (G H S : Vec p.d) {q : ℝ}
    (i : Fin p.k) (hq : 0 ≤ q) (h : W * dual (p.H i) S ^ 2 ≤ m i ^ 2 * q) (a : ℝ) :
    let x := prob p W m G i
    let y := prob p W m H i
    2 * a * (x - y) * (radius p W m i * (S ⬝ᵥ arm p W m G i)) ≤
      temp p W * (x - y) + y * (value p W m H i - pool p W m H -
        (value p W m G i - pool p W m G)) + 2 * a ^ 2 * q * (x + y) := by
  have hk : 0 < p.k := by have := i.isLt; omega
  have hb := zero_lt_one.trans_le (beta_one p hk)
  have ht := temp_pos hk hW
  have h1 : reg p W i ≤ temp p W := by
    apply div_le_div_of_nonneg_left hW.le hb
    rw [factor_sq]
    exact le_add_of_nonneg_right (c_nn i)
  have h2 : (radius p W m i * (S ⬝ᵥ arm p W m G i)) ^ 2 ≤ temp p W * q := by
    refine le_trans ?_ ((scaled_secant hW hm S i h).trans (mul_le_mul_of_nonneg_right h1 hq))
    rw [mul_pow, mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (dual_abs _ _ _ (arm_opt p W m G i).1) 2
  dsimp only
  have h3 := entropy_move (prob_pos W m G i) (prob_pos W m H i) ht hq h2 a
  rw [← prob_log hW m H i, ← prob_log hW m G i]
  linarith

lemma pool_move (hk : 0 < p.k) (hW : 0 < W) (hm : ∀ i, 0 < m i) (G H S : Vec p.d)
    {q a : ℝ} (hq : 0 ≤ q) (ha : 0 < a)
    (h : ∀ i, W * dual (p.H i) S ^ 2 ≤ m i ^ 2 * q) :
    2 * a * (S ⬝ᵥ (mix p W m G - mix p W m H)) + (G - H) ⬝ᵥ mix p W m H ≤
      pool p W m G - pool p W m H + 8 * a ^ 2 * q := by
  have ht (i : Fin p.k) :
      2 * a * ((prob p W m G i * radius p W m i * (S ⬝ᵥ arm p W m G i)) -
        (prob p W m H i * radius p W m i * (S ⬝ᵥ arm p W m H i))) +
        prob p W m H i * radius p W m i * ((G - H) ⬝ᵥ arm p W m H i) ≤
      temp p W * (prob p W m G i - prob p W m H i) +
        prob p W m H i * (pool p W m G - pool p W m H) +
        2 * a ^ 2 * q * (prob p W m G i + 3 * prob p W m H i) := by
    have h1 := mul_le_mul_of_nonneg_left (arm_move hW hm G H S i (h i) ha)
      (prob_pos W m H i).le
    rw [dotProduct_sub] at h1
    have h2 := prob_move hW hm G H S i hq (h i) a
    dsimp only at h2
    linarith
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    Finset.sum_sub_distrib, prob_sum hk] at hs
  simp only [mix, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  linarith

end LongTails.Proofs.ExploratoryAcceleration
