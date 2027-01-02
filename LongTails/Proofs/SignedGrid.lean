import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

noncomputable section

open Finset Polynomial
open scoped Nat

namespace LongTails.Proofs.SignedGrid

def nodes (m : ℕ) := Ico 1 (m + 1)

lemma mem {m j : ℕ} : j ∈ nodes m ↔ 1 ≤ j ∧ j ≤ m := by
  simp [nodes]

lemma card (m : ℕ) : #(nodes m) = m := by simp [nodes]

lemma fac (m : ℕ) : (∏ k ∈ nodes m, (k : ℝ)) = (m ! : ℝ) := by
  unfold nodes
  rw [← Nat.cast_prod, Finset.prod_Ico_id_eq_factorial]

lemma translated (a m : ℕ) :
    (a ! : ℝ) * (∏ k ∈ nodes m, ((a : ℝ) + k)) = ((a + m)! : ℝ) := by
  induction m with
  | zero => simp [nodes]
  | succ m ih =>
    unfold nodes at *
    rw [prod_Ico_succ_top (by omega : 1 ≤ m + 1), ← mul_assoc, ih,
      ← Nat.add_assoc, Nat.factorial_succ]
    push_cast
    ring

lemma fac_compare (m j : ℕ) (hj : j ≤ m) :
    (m ! : ℝ) ^ 2 ≤ ((m-j)! : ℝ) * ((m+j)! : ℝ) := by
  have p := translated (m-j) j
  rw [Nat.sub_add_cancel hj] at p
  have h : (∏ k ∈ nodes j, ((m : ℝ) - j + k)) ≤ ∏ k ∈ nodes j, ((m : ℝ) + k) := by
    have hm : (j : ℝ) ≤ m := by exact_mod_cast hj
    exact prod_le_prod₀ (fun k _ => add_nonneg (sub_nonneg.mpr hm) (Nat.cast_nonneg k))
      (fun k _ => by linarith [Nat.cast_nonneg (α := ℝ) j])
  rw [← Nat.cast_sub hj] at h
  have H := mul_le_mul_of_nonneg_left h (show 0 ≤ ((m-j)! : ℝ) by positivity)
  rw [p] at H
  rw [sq, ← translated m j, mul_left_comm ((m-j)! : ℝ)]
  exact mul_le_mul_of_nonneg_left H (by positivity)

lemma below (j : ℕ) (hj : 1 ≤ j) :
    (∏ k ∈ Ico 1 j, |(j : ℝ) - k|) = ((j-1)! : ℝ) := by
  rw [← fac]
  refine prod_bij' (fun k _ => j-k) (fun k _ => j-k) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem]; rw [mem_Ico] at hk; omega
  · intro k hk; rw [mem] at hk; rw [mem_Ico]; omega
  · intro k hk; rw [mem_Ico] at hk; omega
  · intro k hk; rw [mem] at hk; omega
  · intro k hk
    have he := (mem_Ico.mp hk).2.le
    rw [Nat.cast_sub he, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he))]

lemma above (m j : ℕ) :
    (∏ k ∈ Ico (j+1) (m+1), |(j : ℝ) - k|) = ((m-j)! : ℝ) := by
  rw [← fac]
  refine prod_bij' (fun k _ => k-j) (fun k _ => k+j) ?_ ?_ ?_ ?_ ?_
  · intro k hk; rw [mem]; rw [mem_Ico] at hk; omega
  · intro k hk; rw [mem] at hk; rw [mem_Ico]; omega
  · intro k hk; rw [mem_Ico] at hk; omega
  · intro k hk; rw [mem] at hk; omega
  · intro k hk
    have he : j ≤ k := by rw [mem_Ico] at hk; omega
    rw [Nat.cast_sub he, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast he))]

lemma grid_bound (m j : ℕ) (hj : j ∈ nodes m) :
    (∏ k ∈ (nodes m).erase j, (k : ℝ)^2) ≤
      2 * ∏ k ∈ (nodes m).erase j, |(j : ℝ)^2 - (k : ℝ)^2| := by
  obtain ⟨hl, hu⟩ := mem.mp hj
  have jpos : 0 < (j : ℝ) := by exact_mod_cast hl
  have h0 := mul_prod_erase (nodes m) (fun k => (k : ℝ)) hj
  rw [fac] at h0
  have h1 := mul_prod_erase (nodes m) (fun k => (j : ℝ) + k) hj
  have h2 := translated j m
  rw [← h1, Nat.add_comm j m] at h2
  have hs : (nodes m).erase j = Ico 1 j ∪ Ico (j+1) (m+1) := by
    ext k
    simp only [mem_erase, mem, mem_union, mem_Ico]
    omega
  have hd : Disjoint (Ico 1 j) (Ico (j+1) (m+1)) := by
    rw [disjoint_left]
    intro k hk hk'
    rw [mem_Ico] at hk hk'
    omega
  have h3 : (j : ℝ) * (∏ k ∈ (nodes m).erase j, |(j : ℝ) - k|) =
      (j ! : ℝ) * ((m-j)! : ℝ) := by
    rw [hs, prod_union hd, below j hl, above, ← mul_assoc]
    have h : (j : ℝ) * ((j-1)! : ℝ) = j ! := by
      cases j with
      | zero => omega
      | succ j => simp [Nat.factorial_succ]
    rw [h]
  have h4 (k : ℕ) : |(j : ℝ)^2 - (k : ℝ)^2| = |(j : ℝ) - k| * (j + (k : ℝ)) := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + k), mul_comm]
  simp_rw [h4]
  rw [prod_mul_distrib, prod_pow]
  apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ)^2 by positivity)
  rw [← mul_pow, h0]
  refine (fac_compare m j hu).trans (le_of_eq ?_)
  rw [← h2]
  linear_combination -2 * (j : ℝ) * (∏ k ∈ (nodes m).erase j, ((j : ℝ) + k)) * h3

lemma grid_plus (m j : ℕ) (hj : j ∈ nodes m) :
    (∏ k ∈ (nodes m).erase j, ((k : ℝ)^2 + 1)) ≤
      ((m : ℝ) + 1) * ∏ k ∈ (nodes m).erase j, (k : ℝ)^2 := by
  let s := (nodes m).erase j
  have ha : (∏ k ∈ s, ((k : ℝ)^2 + 1)) ≤ ∏ k ∈ s, ((k : ℝ) * (1+k)) := by
    refine prod_le_prod₀ (fun k _ => by positivity) ?_
    intro k hk
    have h : (1 : ℝ) ≤ k := by exact_mod_cast (mem.mp (mem_erase.mp hk).2).1
    nlinarith
  rw [prod_mul_distrib] at ha
  have h1 := mul_prod_erase (nodes m) (fun k => (k : ℝ)) hj
  rw [fac] at h1
  have h2 := translated 1 m
  rw [← mul_prod_erase _ _ hj, Nat.add_comm 1 m, Nat.factorial_succ m] at h2
  simp only [Nat.factorial_one, Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_add] at h2
  have h3 : (∏ k ∈ s, (1 + (k : ℝ))) ≤ (m + (1 : ℝ)) * ∏ k ∈ s, (k : ℝ) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < j by exact_mod_cast (mem.mp hj).1)
    rw [mul_left_comm (j : ℝ) (m + (1 : ℝ)), show (j : ℝ) * ∏ k ∈ s, (k : ℝ) = m ! from h1,
      ← h2]
    exact mul_le_mul_of_nonneg_right (by simp) (prod_nonneg fun k _ => by positivity)
  refine ha.trans ?_
  rw [prod_pow, sq, mul_left_comm ((m : ℝ) + 1)]
  exact mul_le_mul_of_nonneg_left h3 (prod_nonneg fun k _ => by positivity)

def square (i : ℕ) : ℂ := (i : ℂ)^2

lemma sq_dist (j k : ℕ) :
    ‖square j - square k‖ = |(j : ℝ)^2 - (k : ℝ)^2| := by
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  simp only [square, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_natCast]

lemma square_inj : Function.Injective square := by
  intro i j h
  have ha := sq_dist i j
  rw [h, sub_self, norm_zero, eq_comm, abs_eq_zero, sub_eq_zero] at ha
  exact_mod_cast (show (i : ℝ) = j by
    nlinarith [Nat.cast_nonneg (α := ℝ) i, Nat.cast_nonneg (α := ℝ) j])

lemma basis_bound (m j : ℕ) (hj : j ∈ nodes m) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖(Lagrange.basis (nodes m) square j).eval z‖ ≤ 2 * (m + (1 : ℝ)) := by
  let s := (nodes m).erase j
  have hn : (∏ k ∈ s, ‖z - square k‖) ≤ ∏ k ∈ s, ((k : ℝ)^2 + 1) := by
    refine prod_le_prod₀ (fun k _ => norm_nonneg _) ?_
    intro k _
    have ht : ‖square k‖ = (k : ℝ)^2 := by simp [square]
    exact (norm_sub_le _ _).trans (by linarith)
  have hp : 0 < ∏ k ∈ s, ‖square j - square k‖ := by
    refine prod_pos fun k hk => norm_sub_pos_iff.mpr (square_inj.ne ?_)
    exact (mem_erase.mp hk).1.symm
  rw [Lagrange.basis, eval_prod]
  simp only [Lagrange.basisDivisor, eval_mul, eval_C,
    eval_sub, eval_X, norm_prod, norm_mul, norm_inv, prod_mul_distrib, prod_inv_distrib]
  rw [inv_mul_le_iff₀ hp]
  refine hn.trans ((grid_plus m j hj).trans ?_)
  have ha := mul_le_mul_of_nonneg_left (grid_bound m j hj) (by positivity : 0 ≤ (m : ℝ) + 1)
  simp_rw [sq_dist]
  exact ha.trans_eq (by ring)

lemma disk {m : ℕ} {f : ℂ[X]} (hd : f.natDegree < m) {b : ℝ}
    (hb : ∀ j ∈ nodes m, ‖f.eval (square j)‖ ≤ b) (z : ℂ) (hz : ‖z‖ ≤ 1) :
    ‖f.eval z‖ ≤ m * (b * (2 * (m + (1 : ℝ)))) := by
  have hf : f.degree < ↑(#(nodes m)) := by
    rw [card]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)
  conv_lhs => rw [Lagrange.eq_interpolate square_inj.injOn hf, Lagrange.interpolate_apply]
  rw [eval_finsetSum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ nodes m, b * (2 * (m + (1 : ℝ))) := by
      apply sum_le_sum
      intro j hj
      rw [eval_mul, eval_C, norm_mul]
      exact mul_le_mul (hb j hj) (basis_bound m j hj z hz) (norm_nonneg _)
        ((norm_nonneg _).trans (hb j hj))
    _ = _ := by rw [sum_const, card, nsmul_eq_mul]

end LongTails.Proofs.SignedGrid
