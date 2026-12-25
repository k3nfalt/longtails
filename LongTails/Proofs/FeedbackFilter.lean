import LongTails.Algorithms.TimedErrorFeedback
import LongTails.Proofs.MixedNoiseGeometry

open OracleTemplate
open LongTails.Setups.TimedErrorFeedback LongTails.Algorithms.TimedErrorFeedback

namespace LongTails.Proofs.TimedFeedback

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma filterSum_affine {m : ℕ} (hm : 0 < m) (u g : E) (r S : ℕ → E)
    (hs : ∀ i < 2 * m, S i = u + ((i : ℝ) + 1) • g - r i) :
    filterSum m S = u + (2 * (m : ℝ)) • g - filterSum m r := by
  let v := u + (2 * (m : ℝ)) • g
  have h (i : ℕ) (hi : i ∈ Finset.range m) :
      (2 : ℝ) • S (m + i) - S (2 * i + 1) =
        v - ((2 : ℝ) • r (m + i) - r (2 * i + 1)) := by
    have := Finset.mem_range.mp hi
    rw [hs _ (by omega), hs _ (by omega)]
    push_cast
    dsimp [v]
    module
  unfold filterSum
  rw [Finset.sum_congr rfl h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, inv_smul_smul₀ (by positivity : (m : ℝ) ≠ 0)]

omit [InnerProductSpace ℝ E] in
lemma subsum (r : ℕ → E) (m : ℕ) (j : ℕ → ℕ)
    (hi : Function.Injective j) (hb : ∀ i < m, j i < 2 * m) :
    ∑ i ∈ Finset.range m, ‖r (j i)‖ ^ 2 ≤ ∑ i ∈ Finset.range (2 * m), ‖r i‖ ^ 2 := by
  apply Finset.sum_le_sum_of_injOn j
  · exact hi.injOn
  · intro t ht
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_range.mpr (hb i (Finset.mem_range.mp hi'))
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => sq_nonneg _

lemma filterSum_energy {m : ℕ} (hm : 0 < m) (r : ℕ → E) :
    (m : ℝ) * ‖filterSum m r‖ ^ 2 ≤ 10 * ∑ i ∈ Finset.range (2 * m), ‖r i‖ ^ 2 := by
  let v := fun i => (2 : ℝ) • r (m+i) - r (2*i+1)
  have hb (i : ℕ) : ‖v i‖ ^ 2 ≤ 8 * ‖r (m+i)‖ ^ 2 + 2 * ‖r (2*i+1)‖ ^ 2 := by
    have h := norm_sub_le ((2 : ℝ) • r (m+i)) (r (2*i+1))
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by
      nlinarith [sq_nonneg (2 * ‖r (m+i)‖ - ‖r (2*i+1)‖)])
  have h := Finset.sum_le_sum (s := Finset.range m) (fun i _ => hb i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h
  have hc := MixedNoise.norm_sum_sq_le (Finset.range m) v
  rw [Finset.card_range] at hc
  change (m : ℝ) * ‖(m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, v i‖ ^ 2 ≤ _
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (m : ℝ)⁻¹)]
  calc
    _ = ‖∑ i ∈ Finset.range m, v i‖ ^ 2 / (m : ℝ) := by field_simp
    _ ≤ ∑ i ∈ Finset.range m, ‖v i‖ ^ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    _ ≤ _ := by
      have h₁ := subsum r m (fun i => m+i)
        (by intro i j hij; dsimp only at hij; omega) (by intro i hi; omega)
      have h₂ := subsum r m (fun i => 2*i+1)
        (by intro i j hij; dsimp only at hij; omega) (by intro i hi; omega)
      linarith

lemma extend_total (g : E → E) (xs : List E) (x : E) (k : ℕ) :
    total g (extend xs x k) = total g xs + (k : ℝ) • g x := by
  simp [extend, total, List.sum_replicate, Nat.cast_smul_eq_nsmul, add_comm]

omit [InnerProductSpace ℝ E] in
lemma extend_energy (r : List E → E) (xs : List E) (x : E) (k : ℕ) :
    energy r (extend xs x k) = energy r xs +
      ∑ i ∈ Finset.range k, ‖r (extend xs x (i+1))‖ ^ 2 := by
  induction k with
  | zero => simp [extend]
  | succ k ih =>
    rw [show extend xs x (k+1) = x :: extend xs x k by simp [extend, List.replicate_succ],
      energy, ih, Finset.sum_range_succ, add_assoc]
    simp [extend, List.replicate_succ]

noncomputable def truth (m : ℕ) (g : E → E) (xs : List E) : E :=
  (2 * (m : ℝ))⁻¹ • total g xs

lemma truth_succ {m : ℕ} (hm : 0 < m) (g : E → E) (xs : List E) (x : E) :
    truth m g (extend xs x (2*m)) = truth m g xs + g x := by
  rw [truth, truth, extend_total, smul_add, Nat.cast_mul, Nat.cast_ofNat,
    inv_smul_smul₀ (by positivity : 2 * (m : ℝ) ≠ 0)]

lemma filtered {m : ℕ} (hm : 0 < m) (g : E → E) (r : List E → E) (xs : List E) (x : E) :
    let ys := extend xs x (2*m)
    4 * (m : ℝ) ^ 3 *
        ‖truth m g ys - estimate m (readings g r xs (x,2*m))‖ ^ 2 ≤
      10 * (energy r ys - energy r xs) := by
  let v := fun i => r (extend xs x (i+1))
  have ha := filterSum_affine hm (total g xs) (g x) v (readings g r xs (x,2*m)) (by
    intro i hi
    simp [readings, hi, extend_total, v])
  have hb := filterSum_energy hm v
  dsimp only
  rw [truth, estimate, ha, extend_total, Nat.cast_mul, Nat.cast_ofNat,
    ← smul_sub, sub_sub_cancel, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 * (m : ℝ))⁻¹),
    extend_energy, add_sub_cancel_left]
  convert hb using 1
  field_simp
  ring

omit [InnerProductSpace ℝ E] in
lemma square_add (x y : E) : ‖x+y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  nlinarith [sq_nonneg (‖x‖ - ‖y‖), pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x y) 2]

omit [InnerProductSpace ℝ E] in
lemma square_sub (x y : E) : ‖x-y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  simpa [sub_eq_add_neg] using square_add x (-y)

lemma round_error {d : ℕ} {s : ℝ} (hs : 0 < s) (x : Vec d) :
    ‖x - liftCode s (quant s x)‖ ^ 2 ≤ d * s ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin d, s ^ 2 := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hlo := (le_div_iff₀ hs).mp (Int.floor_le (x j / s))
      have hhi := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one (x j / s))
      change (x j - s * (⌊x j / s⌋ : ℝ)) ^ 2 ≤ _
      exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by simp

end LongTails.Proofs.TimedFeedback
