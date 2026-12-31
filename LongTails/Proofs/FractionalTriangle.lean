import LongTails.Proofs.FractionalCoefficients

noncomputable section

open Finset Matrix

namespace LongTails.Proofs.Fractional

open LongTails.Algorithms.Fractional

variable {n : ℕ} {p : ℝ}

@[simp] lemma tri_diag (i : Fin n) : triangle p n i i = 1 := by simp [triangle]

lemma tri_lower (p : ℝ) (n : ℕ) : (triangle p n).IsLowerTriangular := by
  intro i j h
  simp [triangle, show ¬j ≤ i from not_le.mpr (show i < j from h)]

lemma tri_unit (p : ℝ) (n : ℕ) : IsUnit (triangle p n) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_of_isLowerTriangular _ (tri_lower p n)]
  simp

lemma tri_row (i : Fin n) (f : ℕ → ℝ) :
    ∑ j : Fin n, triangle p n i j * f j.val =
      ∑ j ∈ range (i.val + 1), coeff p j * f (i.val - j) := by
  simp only [triangle, of_apply, ite_mul, zero_mul]
  rw [Fin.sum_univ_eq_sum_range
    (fun j => if j ≤ i.val then coeff p (i.val - j) * f j else 0),
    ← sum_range_reflect _ (i.val + 1)]
  symm
  trans ∑ j ∈ range (i.val + 1), if j ≤ i.val then coeff p (i.val - j) * f j else 0
  · apply sum_congr rfl
    intro j hj
    have h := Nat.le_of_lt_succ (mem_range.mp hj)
    simp [h, Nat.sub_sub_self h]
  · apply sum_subset (range_mono i.isLt)
    intro j _ hj
    simp [show ¬ j ≤ i.val by simpa [Nat.lt_succ_iff] using hj]

def ramp (n : ℕ) : Fin n → ℝ := fun i => (i.val : ℝ) + 1

lemma tri_ramp (i : Fin n) : (triangle p n *ᵥ ramp n) i = rampSum p i.val := by
  change ∑ j : Fin n, triangle p n i j * ((j.val : ℝ) + 1) = _
  rw [tri_row i (fun j => (j : ℝ) + 1)]
  apply sum_congr rfl
  intro j hj
  rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hj))]
  ring

lemma tri_column (hp' : p < 1) (j : Fin n) : 0 < ∑ k : Fin n, triangle p n k j := by
  rw [← Equiv.sum_comp (Fin.revPerm (n := n))]
  have h : ∀ i : Fin n, triangle p n (Fin.revPerm i) j = triangle p n j.rev i := by
    intro i
    simp only [triangle, of_apply, Fin.revPerm_apply, Fin.val_rev]
    split_ifs with h₁ h₂ h₂
    · congr 1; omega
    · omega
    · omega
    · rfl
  simp_rw [h]
  have he := tri_row (p := p) j.rev (fun _ => 1)
  simp only [mul_one] at he
  rw [he]
  exact mass_pos hp' _

lemma gram_neg_aux (hp : 0 < p) (hp' : p < 1) {i j : Fin n} (hij : i < j) :
    ((triangle p n)ᵀ * triangle p n) i j < 0 := by
  have ht : triangle p n j i < 0 := by
    simp only [triangle, of_apply, ite_eq_left (show i.val ≤ j.val from hij.le)]
    exact coeff_neg hp hp' (Nat.sub_pos_of_lt hij)
  refine lt_of_le_of_lt ?_ (mul_neg_of_neg_of_pos ht (tri_column hp' j))
  rw [Matrix.mul_apply, Finset.mul_sum]
  apply sum_le_sum
  intro k _
  rw [transpose_apply]
  rcases lt_trichotomy k j with h | rfl | h
  · simp [triangle, show ¬ j ≤ k from not_le.mpr h]
  · exact le_rfl
  · apply mul_le_mul_of_nonpos_right
    · simp only [triangle, of_apply, ite_eq_left (show i.val ≤ j.val from hij.le),
        ite_eq_left (show i.val ≤ k.val from (hij.trans h).le)]
      exact coeff_mono hp hp' (Nat.sub_pos_of_lt hij) (Nat.sub_le_sub_right h.le _)
    · simp only [triangle, of_apply, ite_eq_left (show j.val ≤ k.val from h.le)]
      exact (coeff_neg hp hp' (Nat.sub_pos_of_lt h)).le

lemma gram_neg (hp : 0 < p) (hp' : p < 1) (i j : Fin n) (hne : i ≠ j) :
    ((triangle p n)ᵀ * triangle p n) i j < 0 := by
  rcases lt_or_gt_of_ne hne with h | h
  · exact gram_neg_aux hp hp' h
  · change ((triangle p n)ᵀ * triangle p n)ᵀ j i < 0
    rw [transpose_mul, transpose_transpose]
    exact gram_neg_aux hp hp' h

end LongTails.Proofs.Fractional
