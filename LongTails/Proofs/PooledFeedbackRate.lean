import LongTails.Proofs.PooledFeedbackMomentum

open LongTails.Algorithms.PooledErrorFeedback
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PooledFeedback

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma potential_lower {L : ℝ} (hL : 0 < L) (f : E → ℝ) (u : E)
    (s : Momentum E) (e : E) :
    L * mass s.k * (f s.x - f u) + L ^ 2 * ‖s.z - u‖ ^ 2 ≤
      potential L f u s e + (s.k : ℝ) ^ 2 * ‖e‖ ^ 2 := by
  have h := mul_le_mul_of_nonneg_left (real_inner_le_norm e (s.z - u))
    (by positivity : 0 ≤ (s.k : ℝ) * L)
  unfold potential
  linarith only [h, sq_nonneg ((s.k : ℝ) * ‖e‖ - L * ‖s.z - u‖),
    show 0 ≤ (s.k : ℝ) * L * (‖e‖ * ‖s.z - u‖) by positivity]

lemma absorb {n U x y : ℝ} (hn : 1 ≤ n) (hx : x ^ 2 ≤ 9 * U) :
    x * y ≤ n ^ 2 * y ^ 2 + 4 * U / n := by
  have hp : 0 < n := by linarith
  have hu : 0 ≤ U := by nlinarith [sq_nonneg x]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * n ^ 2 by positivity)
  rw [mul_add, show 4 * n ^ 2 * (4 * U / n) = 16 * n * U by field_simp; ring]
  linarith only [hx, sq_nonneg (x - 2 * n ^ 2 * y), mul_le_mul_of_nonneg_right hn hu, hu]

lemma accelerated_rate [CompleteSpace E] {L R : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (u : E) (hmin : IsMinOn f Set.univ u) (hu : ‖u‖ ≤ R)
    (s : ℕ → Momentum E) (e : ℕ → E) (N : ℕ) (hN : 0 < N)
    (hs : s 0 = ⟨0, 0, 0⟩) (he : e 0 = 0)
    (hstep : ∀ k, s (k+1) = advance L (s k) (g (center (s k)) + e k - e (k+1))) :
    L * (N : ℝ) ^ 2 * (f (s N).x - f u) ≤
      16 * ((L * R) ^ 2 + (N : ℝ) ^ 2 * ∑ i ∈ Finset.range N, ‖e (i+1)‖ ^ 2) := by
  let n : ℝ := N
  let B (k : ℕ) := ∑ i ∈ Finset.range k, ‖e i‖ ^ 2
  let U := (L * R) ^ 2 + n ^ 2 * B (N+1)
  have hn : 1 ≤ n := by unfold n; exact_mod_cast (show 1 ≤ N from hN)
  have hn' : 0 < n := by linarith
  have hb (k : ℕ) : 0 ≤ B k := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hU : 0 ≤ U := add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (hb _))
  have hk (k : ℕ) : (s k).k = k := by
    induction k with
    | zero => rw [hs]
    | succ i ih => rw [hstep]; exact congrArg Nat.succ ih
  have bs (k : ℕ) : B (k+1) = B k + ‖e k‖ ^ 2 := Finset.sum_range_succ _ _
  have haux (k : ℕ) (h : k ≤ N)
      (hp : potential L f u (s k) (e k) ≤
        2 * U + 2 * n ^ 2 * B k + k * (4 * U / n)) :
      L * mass k * (f (s k).x - f u) + L ^ 2 * ‖(s k).z - u‖ ^ 2 ≤ 8 * U := by
    have hk' : (k : ℝ) ≤ n := by unfold n; exact_mod_cast h
    have h₁ := potential_lower hL f u (s k) (e k)
    rw [hk] at h₁
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg k) hk' 2) (sq_nonneg ‖e k‖)
    have h₃ := mul_le_mul_of_nonneg_right hk' (by positivity : 0 ≤ 4 * U / n)
    rw [mul_div_cancel₀ _ hn'.ne'] at h₃
    have h₄ : B (k+1) ≤ B (N+1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        (fun i _ _ => sq_nonneg _)
    rw [bs] at h₄
    have h₅ : n ^ 2 * B (N+1) ≤ U := le_add_of_nonneg_left (sq_nonneg _)
    linarith only [hp, h₁, h₂, h₃, mul_le_mul_of_nonneg_left h₄ (sq_nonneg n),
      h₅, mul_nonneg (sq_nonneg n) (sq_nonneg ‖e k‖)]
  have hpot (k : ℕ) (h : k ≤ N) : potential L f u (s k) (e k) ≤
      2 * U + 2 * n ^ 2 * B k + k * (4 * U / n) := by
    induction k with
    | zero =>
      simp only [hs, potential, mass, B, Nat.cast_zero, zero_mul, zero_div, mul_zero,
        zero_sub, norm_neg, sub_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      have hlr : (L * R) ^ 2 ≤ U := le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (hb _))
      linarith only [hlr, mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg L)]
    | succ k ih =>
      have ht := ih (by omega)
      have hy := haux k (by omega) ht
      have hx : (L * ‖(s k).z - u‖) ^ 2 ≤ 9 * U := by
        linarith only [hU, hy, mul_nonneg (mul_nonneg hL.le (mass_nonneg k))
          (sub_nonneg.mpr (hmin (Set.mem_univ (s k).x)))]
      have hh := momentum_step hL hc hg hl (s k) u (e k) (e (k+1))
      rw [hk, ← hstep] at hh
      have ha : (k : ℝ) + 1 ≤ n := by unfold n; exact_mod_cast h
      have hs' := mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) ha 2) (sq_nonneg ‖e k‖)
      rw [bs, Nat.cast_succ]
      linarith only [ht, hh, hs', absorb (y := ‖e k‖) hn hx]
  have hlast := haux N le_rfl (hpot N le_rfl)
  have hend : B (N+1) = ∑ i ∈ Finset.range N, ‖e (i+1)‖ ^ 2 := by
    simp [B, Finset.sum_range_succ', he]
  have hmass : (N : ℝ) ^ 2 ≤ 2 * mass N := by
    unfold mass
    linarith [Nat.cast_nonneg (α := ℝ) N]
  dsimp only [U, n] at hlast
  rw [hend] at hlast
  linarith only [hlast, mul_nonneg (sq_nonneg L) (sq_nonneg ‖(s N).z - u‖),
    mul_le_mul_of_nonneg_right hmass (mul_nonneg hL.le
      (sub_nonneg.mpr (hmin (Set.mem_univ (s N).x))))]

end LongTails.Proofs.PooledFeedback
