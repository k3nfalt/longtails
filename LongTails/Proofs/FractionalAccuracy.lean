import LongTails.Algorithms.FractionalMonotone
import LongTails.Proofs.FractionalMonotonicity

noncomputable section

open Finset LongTails.Algorithms.Fractional LongTails.Setups.RelativeMonotoneEquations
open scoped Real RealInnerProductSpace

namespace LongTails.Proofs.Fractional

variable {P : Params} {n : ℕ}

lemma rescale_error (hα : 0 ≤ P.α) (hu : P.α < 1) {r g : Point P}
    (hr : ‖r - g‖ ≤ P.α * ‖g‖) :
    ‖rescale P.α r - g‖ ≤ P.α * ‖rescale P.α r‖ := by
  let h := rescale P.α r
  let t := 1 - P.α ^ 2
  have ht : 0 < t := by unfold t; nlinarith
  have he : t • h = r := smul_inv_smul₀ ht.ne' r
  have hs := pow_le_pow_left₀ (norm_nonneg _) hr 2
  rw [← he, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos ht,
    real_inner_smul_left] at hs
  change ‖h - g‖ ≤ P.α * ‖h‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sub_sq_real]
  apply le_of_mul_le_mul_left _ ht
  unfold t at *
  linarith only [hs]

lemma shifted_error {F : Point P → Point P}
    (hl : ∀ x y, ‖F x - F y‖ ≤ P.L * ‖x - y‖)
    {b η : ℝ} (hη : 0 < η) (he : P.L * η = b / 2)
    {x h : Point P} (hr : ‖h - F x‖ ≤ P.α * ‖h‖) :
    ‖h - F (x - η • h)‖ ≤ (P.α + b / 2) * ‖h‖ := by
  have hh := hl x (x - η • h)
  rw [sub_sub_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hη, ← mul_assoc, he] at hh
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (F x) _).trans (add_le_add hr hh)

lemma energy_bound {x : Fin n → Point P} {a R : ℝ} (ha : 0 ≤ a)
    (h : a * (∑ i, ‖x i‖ ^ 2) ≤ 2 * R * ∑ i, ‖x i‖) :
    a ^ 2 * (∑ i, ‖x i‖ ^ 2) ≤ 4 * R ^ 2 * n := by
  let S := ∑ i, ‖x i‖ ^ 2
  have hs : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  rcases hs.eq_or_lt with hz | hp
  · change a ^ 2 * S ≤ _
    rw [← hz, mul_zero]
    positivity
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin n => (1 : ℝ)) (fun i => ‖x i‖)
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hc
  have hh := pow_le_pow_left₀ (mul_nonneg ha hs) h 2
  rw [mul_pow, mul_pow] at hh
  apply le_of_mul_le_mul_right _ hp
  unfold S
  linarith only [hh, mul_le_mul_of_nonneg_left hc (sq_nonneg (2 * R))]

lemma scalar_rate {a b L R t m ε : ℝ} (hn : 0 < n) (hb : 0 < b)
    (hL : 0 < L) (hR : 0 ≤ R) (ht : 0 < t)
    (hstep : 4 * L * a = b ^ 2) (hcount : 64 * L * R ≤ ε * b ^ 2 * t)
    {W S : ℝ} (hw : (n : ℝ) * t ^ 2 ≤ 16 * W) (hs : W * m ^ 2 ≤ S)
    (he : a ^ 2 * S ≤ 4 * R ^ 2 * n) : 2 * m ≤ ε := by
  have hm' : (n : ℝ) * t ^ 2 * m ^ 2 ≤ 16 * S := by
    linarith only [mul_le_mul_of_nonneg_right hw (sq_nonneg m), hs]
  have h : (a * t * m) ^ 2 ≤ (8 * R) ^ 2 := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < n by positivity)
    linarith only [mul_le_mul_of_nonneg_left hm' (sq_nonneg a), he]
  have hh := le_of_sq_le_sq h (by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < b ^ 2 * t by positivity)
  rw [← hstep] at hcount ⊢
  linarith only [hcount, mul_le_mul_of_nonneg_left hh hL.le]

lemma minimum_rate {p a b : ℝ} (hp : 0 < p) (hp' : p < 1) (hn : 0 < n)
    (ha : 0 < a) (hb : 0 < b) (hL : 0 < P.L) (hR : 0 ≤ P.R)
    (hstep : 4 * P.L * a = b ^ 2)
    (hcount : 64 * P.L * P.R ≤ P.ε * b ^ 2 * (n : ℝ) ^ p)
    (h : Fin n → Point P)
    (he : let H := fun i => weight (triangle p n) i • h i
          a * (∑ i, ‖H i‖ ^ 2) ≤ 2 * P.R * ∑ i, ‖H i‖)
    (j : Fin n) (hj : ∀ i, ‖h j‖ ≤ ‖h i‖) : 2 * ‖h j‖ ≤ P.ε := by
  refine scalar_rate hn hb hL hR (by positivity) hstep hcount
    (weight_size hp hp' hn) ?_ (energy_bound ha.le he)
  rw [Finset.sum_mul]
  apply sum_le_sum
  intro i _
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hj i) 2) (sq_nonneg _)

end LongTails.Proofs.Fractional
