import LongTails.Proofs.HighProbabilityDescent

open LongTails.Algorithms.HighProbabilityStationarity

noncomputable section

namespace LongTails.Proofs.StrongGrowthDescent

open HighProbabilityDescent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def weight (n : ℕ) (ε : ℝ) (v : E) := min (‖v‖ / ε / n) 1

def bad (ε : ℝ) (v a : E) := (‖v‖ + ε / 64) / 16 < ‖a - v‖

def penalty (n : ℕ) (ε : ℝ) (v a : E) :=
  weight n ε v * ((if (‖v‖ + ε / 64) / 16 < ‖a - v‖ then 1 else 0) - 1 / 8)

def energy (L ε fstar : ℝ) (f : E → ℝ) (x : E) := 128 * L * (f x - fstar) / ε ^ 2

lemma drift_step {L ε : ℝ} {n : ℕ} (hL : 0 < L) (hε : 0 < ε) (hn : 0 < n)
    {f : E → ℝ} (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (fstar : ℝ) (x a : E) (hx : ‖gradient f x‖ / ε ≤ n) :
    energy L ε fstar f (normalizedStep (ε / (128 * L)) x a) + ‖gradient f x‖ / ε / 2 ≤
      energy L ε fstar f x + 1 / 128 + 2 * n * penalty n ε (gradient f x) a := by
  have hd := normalized_descent hg hlip (by positivity : 0 ≤ ε / (128 * L)) hL.le x a
  have hn' : (0 : ℝ) < n := by positivity
  have h₁ : 2 * n * weight n ε (gradient f x) = 2 * (‖gradient f x‖ / ε) := by
    rw [weight, min_eq_left ((div_le_one hn').mpr hx), mul_assoc, mul_div_cancel₀ _ hn'.ne']
  rw [penalty, ← mul_assoc, h₁]
  have h₂ : energy L ε fstar f (normalizedStep (ε / (128 * L)) x a) ≤
      energy L ε fstar f x - (‖gradient f x‖ -
        2 * min ‖a - gradient f x‖ ‖gradient f x‖) / ε + 1 / 256 := by
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (sub_le_sub_right hd fstar) (by positivity : 0 ≤ 128 * L)) (sq_nonneg ε)).trans ?_
    unfold energy
    exact le_of_eq (by field_simp; ring)
  split
  · have h := div_le_div_of_nonneg_right (min_le_right ‖a - gradient f x‖ ‖gradient f x‖) hε.le
    rw [sub_div, mul_div_assoc] at h₂
    linarith [show 0 ≤ ‖gradient f x‖ / ε by positivity]
  · next h =>
    have ha := div_le_div_of_nonneg_right
      ((min_le_left ‖a - gradient f x‖ ‖gradient f x‖).trans (le_of_not_gt h)) hε.le
    rw [div_right_comm, add_div, div_right_comm ε, div_self hε.ne'] at ha
    rw [sub_div, mul_div_assoc] at h₂
    linarith [show 0 ≤ ‖gradient f x‖ / ε by positivity]

lemma path_sum {L ε Δ fstar : ℝ} {n : ℕ} (hL : 0 < L) (hε : 0 < ε) (hn : 0 < n)
    (hsize : 4096 ^ 2 * L * Δ ≤ (n : ℝ) ^ 2 * ε ^ 2)
    {f : E → ℝ} (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hlip : ∀ x y, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hlow : ∀ y, fstar ≤ f y) (x a : ℕ → E)
    (hgap : f (x 0) - fstar ≤ Δ)
    (hstep : ∀ t, x (t + 1) = normalizedStep (ε / (128 * L)) (x t) (a t))
    (hp : ∀ j ≤ 2 * (n * n), ∑ t ∈ Finset.range j,
      penalty n ε (gradient f (x t)) (a t) ≤ (n : ℝ) / 4096) :
    ∑ t ∈ Finset.range (2 * (n * n)), ‖gradient f (x t)‖ / ε ≤ (n : ℝ) ^ 2 / 16 := by
  let G := fun t => ‖gradient f (x t)‖ / ε
  let H := fun t => penalty n ε (gradient f (x t)) (a t)
  let F := fun t => energy L ε fstar f (x t)
  have hf0 : F 0 ≤ (n : ℝ) ^ 2 / 4096 := by
    unfold F energy
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [hsize, mul_le_mul_of_nonneg_left hgap hL.le,
      show 0 ≤ (n : ℝ) ^ 2 * ε ^ 2 by positivity]
  have aux (j : ℕ) (hj : j ≤ 2 * (n * n)) :
      F 0 + j / 128 + 2 * n * (∑ t ∈ Finset.range j, H t) ≤ (n : ℝ) ^ 2 / 32 := by
    have hj' : (j : ℝ) ≤ 2 * ((n : ℝ) * n) := by exact_mod_cast hj
    have hs : ∑ t ∈ Finset.range j, H t ≤ (n : ℝ) / 4096 := hp j hj
    nlinarith [mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n)]
  have ho (j : ℕ) (hj : j ≤ 2 * (n * n)) :
      F j + (∑ t ∈ Finset.range j, G t) / 2 ≤ F 0 + j / 128 +
        2 * n * (∑ t ∈ Finset.range j, H t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hj' : j ≤ 2 * (n * n) := by omega
      have hi := ih hj'
      have hF : F j ≤ (n : ℝ) ^ 2 / 32 := by
        have hnn : 0 ≤ ∑ t ∈ Finset.range j, G t :=
          Finset.sum_nonneg fun _ _ => div_nonneg (norm_nonneg _) hε.le
        linarith [aux j hj']
      have hcap : G j ≤ n := by
        unfold F energy at hF
        rw [div_le_iff₀ (by positivity)] at hF
        unfold G
        rw [div_le_iff₀ hε]
        apply le_of_sq_le_sq _ (by positivity)
        nlinarith only [hF, grad_sq_le_inf hL hg hlip hlow (x j),
          show 0 ≤ (n : ℝ) ^ 2 * ε ^ 2 by positivity]
      have hd : F (j + 1) + G j / 2 ≤ F j + 1 / 128 + 2 * n * H j := by
        unfold F
        rw [hstep]
        exact drift_step hL hε hn hg hlip fstar (x j) (a j) hcap
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_succ]
      linarith
  have hf : 0 ≤ F (2 * (n * n)) := div_nonneg
    (mul_nonneg (by positivity) (sub_nonneg.mpr (hlow _))) (sq_nonneg _)
  have h := (ho _ le_rfl).trans (aux _ le_rfl)
  change ∑ t ∈ Finset.range (2 * (n * n)), G t ≤ _
  linarith

end LongTails.Proofs.StrongGrowthDescent
