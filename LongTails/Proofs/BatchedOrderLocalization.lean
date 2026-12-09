import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic

namespace LongTails.Proofs.BatchedOrderLocalization

open Finset

lemma line_curvature (f : ℕ → ℝ) (J : ℕ) {c : ℝ}
    (hb : ∀ j ≤ J, |f (j + 1) - f j| ≤ c) :
    ∑ j ∈ range J, (f (j + 2) + f j - 2 * f (j + 1)) ≤ 2 * c := by
  have he (n : ℕ) : ∑ j ∈ range n, (f (j + 2) + f j - 2 * f (j + 1)) =
      (f (n + 1) - f n) - (f 1 - f 0) := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; ring
  rw [he]
  linarith [(abs_le.mp (hb 0 (Nat.zero_le _))).1, (abs_le.mp (hb J le_rfl)).2]

lemma affine_upper {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Fintype ι]
    {S : Set E} {f : E → ℝ} (hf : ConvexOn ℝ S f) (g : E →ₗ[ℝ] ℝ)
    {y : E} (hy : y ∈ S) (w : ι → ℝ) (v : ι → E)
    (hw : ∀ i, 0 ≤ w i) (hw1 : ∑ i, w i ≤ 1) (hv : ∀ i, y + v i ∈ S)
    {η : ℝ} (herr : ∀ i, f (y + v i) ≤ f y + g (v i) + η) :
    f (y + ∑ i, w i • v i) ≤ f y + g (∑ i, w i • v i) + η * ∑ i, w i := by
  let r := 1 - ∑ i, w i
  have h := hf.map_add_sum_le (t := Finset.univ) (v := r) (w := w)
    (fun i _ => hw i) (sub_add_cancel _ _) (fun i _ => hv i) (sub_nonneg.mpr hw1) hy
  have he : r • y + ∑ i, w i • (y + v i) = y + ∑ i, w i • v i := by
    simp only [smul_add, sum_add_distrib, ← sum_smul]
    rw [← add_assoc, ← add_smul, show r + ∑ i, w i = 1 by dsimp [r]; ring, one_smul]
  rw [he] at h
  refine h.trans ((add_le_add_right (Finset.sum_le_sum (fun i _ =>
    mul_le_mul_of_nonneg_left (herr i) (hw i))) _).trans_eq ?_)
  simp only [r, smul_eq_mul, map_sum, map_smul, mul_add, sum_add_distrib, ← sum_mul]
  ring

lemma affine_lower {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ S f) (y v : E) (hp : y + v ∈ S) (hm : y - v ∈ S)
    (a e : ℝ) (he : f (y - v) ≤ f y - a + e) :
    f y + a - e ≤ f (y + v) := by
  have hc := hf.2 hp hm (by norm_num : 0 ≤ (1 : ℝ)/2) (by norm_num : 0 ≤ (1 : ℝ)/2) (by norm_num)
  have hmid : (1 / 2 : ℝ) • (y + v) + (1 / 2 : ℝ) • (y - v) = y := by module
  rw [hmid] at hc
  simp only [smul_eq_mul] at hc
  linarith

lemma extrapolate {E : Type*} [AddCommGroup E] [Module ℝ E] {S : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ S f) {y x : E} (hy : y ∈ S) (hx : x ∈ S) {t : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) {a e : ℝ}
    (hl : f y + t * (a - e) ≤ f (y + t • (x - y))) : f y + a - e ≤ f x := by
  have hc := hf.2 hy hx (sub_nonneg.mpr ht1) ht.le (sub_add_cancel _ _)
  rw [show (1 - t) • y + t • x = y + t • (x - y) by module] at hc
  simp only [smul_eq_mul] at hc
  by_contra! hn
  nlinarith [mul_pos ht (sub_pos.mpr hn)]

end LongTails.Proofs.BatchedOrderLocalization
