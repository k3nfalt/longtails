import LongTails.Proofs.CorruptionClippedDirection
import LongTails.Proofs.CorruptionClippedExecution
import LongTails.Proofs.GdConvex

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Algorithms.CorruptionClippedSearch
open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {m : ℕ} {ε R η L Δ : ℝ}

lemma faults_sum (x : E) (g : E → ℝ → E) (y : ℕ → E) (ξ : ℕ → ℝ) (hm : 0 < m)
    (η R : ℝ) (N : ℕ) :
    ∑ t ∈ Finset.range N, faults (fun i : Fin m => y (t*m+i.val))
      (fun i => g (point x η R m y t) (ξ (t*m+i.val))) =
      changes g ξ (sites x η R m y) y (N*m) := by
  classical
  induction N with
  | zero => simp [changes]
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.succ_mul, changes, changes, Finset.sum_range_add]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    unfold faults
    apply Finset.sum_congr rfl
    intro i _
    have he : (N*m+i.val) / m = N := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt i.isLt, add_zero]
    simp only [sites, he]

variable [CompleteSpace E]

lemma path_cost {f : E → ℝ} {a : ℝ}
    (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hl : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (ha : ∀ x, a ≤ f x) (x : E) (hΔ : f x - a ≤ Δ)
    (hL : 0 < L) (hε : 0 < ε) (hη : 0 < η) (hstep : L * η = ε / 8)
    (hR : 0 < R) (hm : 0 < m) (N k : ℕ)
    (hinit : Δ ≤ η * (N * ε / 16))
    (hscale : N * ε ^ 2 ≤ R ^ 2)
    (hprice : 1024 * R * k ≤ m * (N * ε))
    (y : ℕ → E) (z : ℕ → Fin m → E)
    (hk : ∑ t ∈ Finset.range N, faults (fun i : Fin m => y (t*m+i.val)) (z t) ≤ k) :
    let X := point x η R m y
    3 / 4 * (∑ t ∈ Finset.range N, ‖gradient f (X t)‖) ≤ N * ε / 4 +
      ∑ t ∈ Finset.range N, debt ε R (gradient f (X t)) (z t) := by
  let X := point x η R m y
  let G := fun t => ‖gradient f (X t)‖
  let S := ∑ t ∈ Finset.range N, G t
  let Y := fun t => fun i : Fin m => y (t*m+i.val)
  let D := fun t => direction (batch R (Y t))
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmove (t : ℕ) : X (t+1) - X t = -(η • D t) := by
    change X t - η • D t - X t = _
    abel
  have hs (t : ℕ) :
      f (X (t+1)) - f (X t) ≤ η * (ε/16 - ⟪gradient f (X t), D t⟫) := by
    have hu := Gradient.smooth_upper_bound hg hl (X t) (X (t+1))
    rw [hmove, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
      Real.norm_eq_abs, abs_of_pos hη] at hu
    have hd := mul_le_of_le_one_right hη.le (direction_le (batch R (Y t)))
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hd 2) hL.le
    unfold D at *
    nlinarith [congrArg (fun r : ℝ => r * η) hstep]
  have hpeak (t : ℕ) (ht : t < N) : G t ≤ 2 * R + ε * S / R := by
    have hv (i : ℕ) : f (X (i+1)) - f (X i) ≤ η * (ε/16 + G i) := by
      apply (hs i).trans
      have hh := (real_inner_le_norm (-gradient f (X i)) (D i)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (direction_le _))
      rw [inner_neg_left, norm_neg] at hh
      exact mul_le_mul_of_nonneg_left (by unfold G; linarith) hη.le
    have hsum := Finset.sum_le_sum (s := Finset.range t) (fun i _ => hv i)
    rw [Finset.sum_range_sub (fun i => f (X i)), ← Finset.mul_sum, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, show X 0 = x from rfl] at hsum
    have ht' : (t : ℝ) ≤ N := by exact_mod_cast ht.le
    have hsub : ∑ i ∈ Finset.range t, G i ≤ S := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono ht.le) (fun i _ _ => norm_nonneg _)
    have hgap : f (X t) - a ≤ η * (N * ε / 8 + S) := by
      have hh := mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right ht' (show 0 ≤ ε/16 by positivity)) hsub) hη.le
      linarith
    have hd := Gradient.descent hL hg hl (X t)
    have he : G t ^ 2 / (2 * L) ≤ η * (N * ε / 8 + S) := by
      unfold G
      linarith [ha (X t - (1/L) • gradient f (X t))]
    rw [div_le_iff₀ (by positivity), show η * (N * ε / 8 + S) * (2 * L) =
      2 * (L*η) * (N * ε / 8 + S) by ring, hstep] at he
    rw [← sub_le_iff_le_add', le_div_iff₀ hR]
    nlinarith [sq_nonneg (G t - R), mul_nonneg hε.le hS, show 0 ≤ (N : ℝ) * ε^2 by positivity]
  let C := 4 * (3 * R + ε * S / R) / m
  have hc : 0 ≤ C := by unfold C; positivity
  have hcost : C * k ≤ N * ε / 32 + S / 8 := by
    have h1 : (k : ℝ) * ε * 1024 ≤ m * R := by
      apply le_of_mul_le_mul_left _ hR
      linarith [mul_le_mul_of_nonneg_right hprice hε.le,
        mul_le_mul_of_nonneg_left hscale (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hm' : 0 < (m : ℝ) := by positivity
    unfold C
    field_simp
    linarith [mul_le_mul_of_nonneg_right h1 hS, mul_le_mul_of_nonneg_right hprice hR.le,
      show 0 ≤ (m : ℝ) * R * S by positivity, show 0 ≤ (m : ℝ) * N * ε * R by positivity]
  let B := fun i => debt ε R (gradient f (X i)) (z i)
  let K := fun i => faults (Y i) (z i)
  have hi (i : ℕ) (hi : i ∈ Finset.range N) :
      f (X (i+1)) - f (X i) ≤ η * (ε * (3/32) + B i + C * K i - 7/8 * G i) := by
    apply (hs i).trans
    apply mul_le_mul_of_nonneg_left _ hη.le
    have hh : 4 * (R + G i) / m ≤ C := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      linarith [hpeak i (Finset.mem_range.mp hi)]
    have hu := direction_cost hε hR hm (gradient f (X i)) (Y i) (z i)
    have hmul := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (K i) : (0:ℝ) ≤ _)
    unfold D B K G at *
    linarith
  have ht := Finset.sum_le_sum hi
  rw [Finset.sum_range_sub (fun i => f (X i)), ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum, show X 0 = x from rfl] at ht
  have hk' : (∑ i ∈ Finset.range N, (K i : ℝ)) ≤ k := by exact_mod_cast hk
  have hh : C * (∑ i ∈ Finset.range N, (K i : ℝ)) ≤ N * ε / 32 + S / 8 :=
    (mul_le_mul_of_nonneg_left hk' hc).trans hcost
  change 3 / 4 * S ≤ N * ε / 4 + ∑ i ∈ Finset.range N, B i
  apply le_of_mul_le_mul_left _ hη
  unfold S at *
  linarith [ha (X N), mul_le_mul_of_nonneg_left hh hη.le,
    show 0 ≤ η * N * ε by positivity]

end

end LongTails.Proofs.CorruptionClippedSearch
