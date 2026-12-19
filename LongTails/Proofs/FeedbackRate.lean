import LongTails.Proofs.FeedbackMomentum

open LongTails.Algorithms.TimedErrorFeedback
open OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.TimedFeedback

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

lemma absorb {a x y U : ℝ} (ha : 1 ≤ a) (hu : 0 ≤ U) (hy : 0 ≤ y)
    (hx : x ^ 2 ≤ 16 * U ^ 2) :
    x * y ≤ 4 * a ^ 2 * y ^ 2 + 2 * U ^ 2 / a - 2 * U ^ 2 / (a+1) := by
  have hp : 0 < a := by linarith
  have hw : x ≤ 4 * U := by nlinarith
  have hq : 4 * U * y ≤ 4 * a ^ 2 * y ^ 2 + U ^ 2 / a ^ 2 := by
    apply le_of_mul_le_mul_left _ (pow_pos hp 2)
    field_simp
    nlinarith only [sq_nonneg (2 * a ^ 2 * y - U)]
  have hl : U ^ 2 / a ^ 2 ≤ 2 * U ^ 2 / a - 2 * U ^ 2 / (a+1) := by
    field_simp
    nlinarith only [mul_nonneg (sq_nonneg U) (sub_nonneg.mpr ha)]
  linarith only [mul_le_mul_of_nonneg_right hw hy,hq,hl]

noncomputable def bill (e : ℕ → E) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, ((i : ℝ)+1)^2 * ‖e i‖^2

lemma rate [CompleteSpace E] {L R : ℝ} {f : E → ℝ} {g : E → E}
    (hL : 0 < L) (hc : ConvexOn ℝ Set.univ f)
    (hg : ∀ x, HasGradientAt f (g x) x)
    (hl : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖)
    (u : E) (hmin : IsMinOn f Set.univ u) (hu : ‖u‖ ≤ R)
    (s : ℕ → Momentum E) (e : ℕ → E) (N : ℕ)
    (hs : s 0 = ⟨0, 0, 0⟩) (he : e 0 = 0)
    (hstep : ∀ k, s (k+1) = advance L (s k) (g (center (s k)) + e k - e (k+1)))
    (hb : bill e (N+1) ≤ (L*R)^2) :
    L * (N : ℝ) ^ 2 * (f (s N).x - f u) ≤ 20 * (L*R)^2 ∧
    ∑ i ∈ Finset.range N, charge L f g (s i) (s (i+1)) ≤ 10 * (L*R)^2 := by
  let U := L*R
  let C (k : ℕ) := ∑ i ∈ Finset.range k, charge L f g (s i) (s (i+1))
  have hk (k : ℕ) : (s k).k = k := by
    induction k with
    | zero => rw [hs]
    | succ i ih => rw [hstep]; exact congrArg Nat.succ ih
  have hC (k : ℕ) : 0 ≤ C k := by
    apply Finset.sum_nonneg
    intro i _
    have hg' : 0 ≤ gap f g (s i).x (center (s i)) := by
      exact sub_nonneg.mpr (Gradient.convex_support hc hg _ _)
    exact add_nonneg (mul_nonneg (mul_nonneg hL.le (mass_nonneg _)) hg') (by positivity)
  have hu' : 0 ≤ R := (norm_nonneg _).trans hu
  have aux (k : ℕ) (h : k ≤ N)
      (hp : potential L f u (s k) (e k) + C k + 2*U^2 / ((k : ℝ)+1) ≤
        4*U^2 + 5 * bill e k) :
      L * mass k * (f (s k).x - f u) + L ^ 2 * ‖(s k).z - u‖ ^ 2 + C k ≤ 10 * U^2 := by
    have h₁ := potential_lower hL f u (s k) (e k)
    rw [hk] at h₁
    have h₂ : bill e (k+1) ≤ U^2 := le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ h))
        (fun i _ _ => by positivity)) hb
    rw [bill, Finset.sum_range_succ] at h₂
    unfold bill at hp
    have h₃ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) k) (le_add_of_nonneg_right zero_le_one) 2)
      (sq_nonneg ‖e k‖)
    linarith only [h₁,h₂,h₃,hp,sq_nonneg U, show 0 ≤ 2*U^2 / ((k : ℝ)+1) by positivity,
      show 0 ≤ ((k : ℝ)+1)^2 * ‖e k‖^2 by positivity]
  have hp (k : ℕ) (h : k ≤ N) :
      potential L f u (s k) (e k) + C k + 2*U^2 / ((k : ℝ)+1) ≤
        4*U^2 + 5 * bill e k := by
    induction k with
    | zero =>
      simp only [hs, he, potential, mass, U, C, bill, Finset.range_zero, Finset.sum_empty,
        Nat.cast_zero, zero_mul, zero_div, zero_sub, norm_neg]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2) (sq_nonneg L)]
    | succ k ih =>
      have ht := ih (by omega)
      have hz : (L * ‖(s k).z - u‖)^2 ≤ 16 * U^2 := by
        rw [mul_pow]
        linarith only [aux k (by omega) ht,hC k,sq_nonneg U,
          mul_nonneg (mul_nonneg hL.le (mass_nonneg k))
            (sub_nonneg.mpr (hmin (Set.mem_univ (s k).x)))]
      have hj := absorb (show 1 ≤ (k : ℝ)+1 by simp)
        (mul_nonneg hL.le hu') (norm_nonneg (e k)) hz
      have hh := momentum_step hL hc hg hl (s k) u (e k) (e (k+1))
      rw [hk, ← hstep] at hh
      unfold bill C at ht ⊢
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      unfold U at *
      linarith only [ht, hh, hj]
  have hend := aux N le_rfl (hp N le_rfl)
  have hw : (N : ℝ)^2 ≤ 2 * mass N := by unfold mass; linarith [Nat.cast_nonneg (α := ℝ) N]
  have hn : 0 ≤ f (s N).x - f u := sub_nonneg.mpr (hmin (Set.mem_univ (s N).x))
  refine ⟨?_, ?_⟩
  · linarith only [hend, hC N, mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hL.le) hn,
      show 0 ≤ L^2 * ‖(s N).z - u‖^2 by positivity]
  · change C N ≤ 10 * U^2
    linarith only [hend, mul_nonneg (mul_nonneg hL.le (mass_nonneg N)) hn,
      show 0 ≤ L^2 * ‖(s N).z - u‖^2 by positivity]

end LongTails.Proofs.TimedFeedback
