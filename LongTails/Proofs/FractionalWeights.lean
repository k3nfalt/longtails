import LongTails.Proofs.FractionalTriangle
import LongTails.Proofs.FractionalModulus

noncomputable section

open Finset Matrix LongTails.Algorithms.Fractional

namespace LongTails.Proofs.Fractional

variable {n : ℕ} {p : ℝ}

lemma ramp_total (n : ℕ) : (n : ℝ) ^ 2 ≤ 2 * ∑ i, ramp n i := by
  unfold ramp
  rw [Fin.sum_univ_eq_sum_range (fun j => (j : ℝ) + 1)]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linarith

lemma ramp_uniform (hp : 0 < p) (hp' : p < 1) (i : Fin n) :
    |(n : ℝ) ^ p * (triangle p n *ᵥ ramp n) i| ≤ 2 * n := by
  rw [tri_ramp]
  obtain ⟨hl,hu⟩ := ramp_bounds hp hp' i.val
  have hn : 0 < (n : ℝ) := by exact_mod_cast i.pos
  have hi : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  have hw : (i.val : ℝ) + 1 ≤ ((i.val : ℝ) + 1) ^ p * (n : ℝ) ^ (1-p) := by
    calc
      _ = ((i.val : ℝ) + 1) ^ p * ((i.val : ℝ) + 1) ^ (1-p) := by
        rw [← Real.rpow_add (by positivity), add_sub_cancel, Real.rpow_one]
      _ ≤ _ := by gcongr
  rw [abs_of_nonneg (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (i.val : ℝ) + 1 by positivity)
  calc
    _ ≤ (n : ℝ) ^ p * rampSum p i.val * (((i.val : ℝ) + 1) ^ p * (n : ℝ) ^ (1-p)) :=
      mul_le_mul_of_nonneg_left hw (by positivity)
    _ = (n : ℝ) * (rampSum p i.val * ((i.val : ℝ) + 1) ^ p) := by
      conv_rhs => lhs; rw [← Real.rpow_one (n : ℝ), ← add_sub_cancel p (1 : ℝ),
        Real.rpow_add hn]
      ring
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left hu hn.le]

lemma modulus_energy (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) :
    ∑ i, ((modulus A *ᵥ x) i) ^ 2 = ∑ i, ((A *ᵥ x) i) ^ 2 := by
  simp only [sq]
  change (modulus A *ᵥ x) ⬝ᵥ (modulus A *ᵥ x) = (A *ᵥ x) ⬝ᵥ (A *ᵥ x)
  rw [← dotProduct_transpose_mulVec, ← dotProduct_transpose_mulVec A x,
    mulVec_mulVec, mulVec_mulVec, modulus_symm, modulus_square]

lemma weight_size (hp : 0 < p) (hp' : p < 1) (hn : 0 < n) :
    (n : ℝ) * ((n : ℝ) ^ p) ^ 2 ≤ 16 * ∑ i, (weight (triangle p n) i) ^ 2 := by
  let A := triangle p n
  let w := weight A
  let r := ramp n
  let t := (n : ℝ) ^ p
  have ht : 0 ≤ t := by unfold t; positivity
  have he : w ⬝ᵥ (modulus A *ᵥ r) = ∑ i, r i := by
    rw [← dotProduct_transpose_mulVec, modulus_symm, weight_eq (tri_unit p n)]
    simp [dotProduct]
  have hb : ∑ i, (t * (modulus A *ᵥ r) i) ^ 2 ≤ (n : ℝ) * (2 * n : ℝ) ^ 2 := by
    simp_rw [mul_pow, ← Finset.mul_sum, modulus_energy, Finset.mul_sum, ← mul_pow]
    calc
      _ ≤ ∑ _ : Fin n, (2 * n : ℝ) ^ 2 := by
        apply sum_le_sum
        intro i _
        exact sq_le_sq.mpr ((ramp_uniform hp hp' i).trans (le_abs_self _))
      _ = _ := by simp
  have hh := sum_mul_sq_le_sq_mul_sq univ w (fun i => t * (modulus A *ᵥ r) i)
  have he' : ∑ i, w i * (t * (modulus A *ᵥ r) i) = t * ∑ i, r i := by
    rw [← he, dotProduct, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [he'] at hh
  have hd := hh.trans (mul_le_mul_of_nonneg_left hb (sum_nonneg (fun _ _ => sq_nonneg _)))
  have hr : t * (n : ℝ)^2 ≤ 2 * (t * ∑ i, r i) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (ramp_total n) ht
  have hsq := pow_le_pow_left₀ (by positivity) hr 2
  apply le_of_mul_le_mul_left _ (show 0 < (n : ℝ)^3 by positivity)
  change (n : ℝ)^3 * (n * t^2) ≤ (n : ℝ)^3 * (16 * ∑ i, (w i)^2)
  linarith only [hsq, hd]

end LongTails.Proofs.Fractional
