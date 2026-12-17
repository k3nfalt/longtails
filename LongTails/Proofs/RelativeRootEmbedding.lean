import LongTails.Proofs.RelativeRootChain

open scoped BigOperators RealInnerProductSpace

namespace LongTails.Proofs.RelativeRootEmbedding

open MintyChainGeometry RelativeRootChain

noncomputable section

variable {d k : ℕ}

abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

def axes (π : Fin (k + 2) ↪ Fin d) : Fin (k+1) ↪ Fin d :=
  ⟨fun i => π i.castSucc, fun _ _ h => Fin.castSucc_injective _ (π.injective h)⟩

def axis (π : Fin (k + 2) ↪ Fin d) : E d :=
  EuclideanSpace.single (π (Fin.last (k+1))) 1

lemma axis_norm (π : Fin (k + 2) ↪ Fin d) : ‖axis π‖ = 1 := by
  simp [axis]

lemma axis_inner (π : Fin (k + 2) ↪ Fin d) (x : E d) :
    ⟪axis π, x⟫ = x (π (Fin.last (k+1))) := by
  simp [axis, PiLp.inner_apply]

def signal (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (x : E d) (i : Fin (k+1)) :=
  shrink δ (x (axes π i))

def forcing (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (x : E d) :=
  lift (axes π) (response (signal δ π (ball 32 x)))

lemma forcing_orthogonal (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (x : E d) :
    ⟪forcing δ π x, axis π⟫ = 0 := by
  rw [forcing, inner_lift]
  apply Finset.sum_eq_zero
  intro j _
  have h : axes π j ≠ π (Fin.last (k+1)) :=
    fun he => Fin.castSucc_ne_last j (π.injective he)
  simp [axis, h]

lemma forcing_norm (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (x : E d) :
    ‖forcing δ π x‖ ≤ 13 := by
  have h : ‖forcing δ π x‖ ^ 2 ≤ 145 := by
    rw [forcing, norm_lift_sq]
    exact response_norm _
  nlinarith

lemma forcing_lip (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (x y : E d) :
    ‖forcing δ π x - forcing δ π y‖ ≤ 50 * ‖x-y‖ := by
  have h (x y : E d) : ∑ i, (signal δ π x i - signal δ π y i) ^ 2 ≤ 4 * ‖x-y‖ ^ 2 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (coordinate_sq_sum (axes π) (x-y))
      (show (0:ℝ) ≤ 4 by norm_num))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hs := pow_le_pow_left₀ (abs_nonneg _)
      (shrink_diff δ (x (axes π i)) (y (axes π i))) 2
    rw [sq_abs, mul_pow, sq_abs] at hs
    norm_num only [Nat.reducePow, show (2:ℝ)^2 = 4 by norm_num] at hs
    exact hs
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp
  rw [forcing, forcing, lift_sub, norm_lift_sq, mul_pow]
  refine (response_diff _ _).trans ?_
  have hb := ball_lipschitz 32 (by norm_num) x y
  have ha : ∑ i, (signal δ π (ball 32 x) i - signal δ π (ball 32 y) i) ^ 2 ≤
      4 * ‖ball 32 x - ball 32 y‖ ^ 2 := by
    exact h (ball 32 x) (ball 32 y)
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2, sq_nonneg ‖x-y‖]

lemma forcing_gap (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (x : E d)
    (hd : 0 ≤ δ) (hs : (k + 1 : ℝ) * δ ^ 2 ≤ 1 / 64)
    (hx : ‖x‖ ≤ 32) (hl : |x (axes π (Fin.last k))| ≤ δ) : 1 / 4 ≤ ‖x - forcing δ π x‖ := by
  have h := coordinate_sq_sum (axes π) (x - forcing δ π x)
  simp only [PiLp.sub_apply, forcing, lift_apply, ball_of_le 32 x hx] at h
  have hh : 1 / 16 ≤ ‖x - forcing δ π x‖ ^ 2 := by
    rw [forcing, ball_of_le 32 x hx]
    exact (response_gap (fun i => x (axes π i)) δ hd hs hl).trans h
  nlinarith [norm_nonneg (x - forcing δ π x)]

def truncated (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (t : ℕ) (x : E d) :=
  lift (axes π) (response (fun i => if i.val < t then signal δ π (ball 32 x) i else 0))

lemma truncated_prefix (δ : ℝ) (π ρ : Fin (k + 2) ↪ Fin d) (t : ℕ) (x : E d)
    (hp : ∀ j : Fin (k+2), j.val ≤ t → π j = ρ j) :
    truncated δ π t x = truncated δ ρ t x := by
  have he : (fun i : Fin (k+1) => if i.val < t then signal δ π (ball 32 x) i else 0) =
      (fun i : Fin (k+1) => if i.val < t then signal δ ρ (ball 32 x) i else 0) := by
    funext i
    split
    · rename_i hi
      have h : axes π i = axes ρ i := hp i.castSucc hi.le
      simp only [signal, h]
    · rfl
  unfold truncated
  rw [he]
  refine lift_congr _ _ _ t ?_ (fun i hi => hp i.castSucc hi)
  intro i hi
  cases i using Fin.cases with
  | zero => simp at hi
  | succ j =>
    have h : ¬ j.val < t := by simp only [Fin.val_succ] at hi; omega
    simp [response, pulse, h]

lemma forcing_eq_truncated (δ : ℝ) (π : Fin (k + 2) ↪ Fin d) (t : ℕ) (x : E d)
    (hp : ∀ j : Fin (k+2), t ≤ j.val → |ball 32 x (π j)| ≤ δ) :
    forcing δ π x = truncated δ π t x := by
  unfold forcing truncated
  congr 2
  funext i
  split
  · rfl
  · rename_i hi
    exact shrink_zero (hp i.castSucc (not_lt.mp hi))

end

end LongTails.Proofs.RelativeRootEmbedding
