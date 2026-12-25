import LongTails.Algorithms.CorruptionClippedSearch
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory OracleTemplate

namespace LongTails.Proofs.CorruptionClippedSearch

open LongTails.Setups.CorruptedStochasticStationarity

noncomputable section

open LongTails.Algorithms.CorruptionClippedSearch

def calls (q : Params) :=
  let S := 1 + q.L * q.Δ / q.ε ^ 2
  let v := q.σ ^ 2 / q.ε ^ 2
  ⌈2 ^ 42 * (S * (1 + v) + q.k * (Real.sqrt S + v))⌉₊

lemma tuning (q : Params) (hv : spec.valid q) :
    let N := rounds q + 1
    let m := width q
    let R := radius q
    0 < m ∧ q.ε ≤ R ∧ 4096 * q.σ ^ 2 ≤ m * q.ε ^ 2 ∧
    16384 * q.σ ^ 2 ≤ R * q.ε ∧ q.Δ ≤ q.ε / (8 * q.L) * (N * q.ε / 16) ∧
    N * q.ε ^ 2 ≤ R ^ 2 ∧ 1024 * R * q.k ≤ m * (N * q.ε) ∧
    N * m ≤ calls q := by
  obtain ⟨hL,hΔ,_,he⟩ := hv
  set S := scale q
  set v := noise q
  let W := Real.sqrt S + v
  have hS : 1 ≤ S := le_add_of_nonneg_right (by positivity : 0 ≤ q.L*q.Δ/q.ε^2)
  have hs : 0 < S := by linarith
  have hv : 0 ≤ v := by unfold v noise; positivity
  have hw : 0 ≤ W := by unfold W; positivity
  have hW : 1 ≤ W := by
    have hh := Real.sqrt_le_sqrt hS
    rw [Real.sqrt_one] at hh
    unfold W
    linarith
  have hsq : S ≤ W ^ 2 := by
    exact (Real.sq_sqrt hs.le).symm.le.trans
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_right hv) 2)
  let D := 1 + v + q.k * W / S
  have hd : 1 ≤ D := by unfold D; exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have hN : 256 * S ≤ ((rounds q + 1 : ℕ) : ℝ) := by
    push_cast
    linarith [show 256 * S ≤ (rounds q : ℝ) from Nat.le_ceil _]
  have hN' : ((rounds q + 1 : ℕ) : ℝ) ≤ 258 * S := by
    push_cast
    have h : (rounds q : ℝ) < 256*S + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm : 2^32 * D ≤ (width q : ℝ) := Nat.le_ceil _
  have hm' : (width q : ℝ) ≤ 2^33 * D := by
    have h : (width q : ℝ) < 2^32 * D + 1 := Nat.ceil_lt_add_one (by
      have : 0 < D := by linarith
      positivity)
    linarith
  have hR : radius q = 2^18 * q.ε * W := rfl
  have hσ : v * q.ε^2 = q.σ^2 := div_mul_cancel₀ _ (by positivity)
  have hΔ' : (S - 1) * q.ε^2 = q.L * q.Δ := by
    unfold S scale
    rw [add_sub_cancel_left, div_mul_cancel₀ _ (by positivity)]
  have hdv : v ≤ D := by unfold D; exact le_add_of_le_of_nonneg (by linarith) (by positivity)
  have hvW : v ≤ W := le_add_of_nonneg_left (Real.sqrt_nonneg _)
  have hds : D * S = S * (1+v) + q.k * W := by unfold D; field_simp
  have hm0 : 0 < (width q : ℝ) := by linarith
  dsimp only
  refine ⟨by exact_mod_cast hm0, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hR]
    linarith [mul_le_mul_of_nonneg_left hW he.le]
  · rw [← hσ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  · rw [hR, ← hσ]
    linarith [mul_le_mul_of_nonneg_right hvW (sq_nonneg q.ε), sq_nonneg q.σ]
  · field_simp
    linarith [mul_le_mul_of_nonneg_right hN (sq_nonneg q.ε),
      mul_le_mul_of_nonneg_right hS (sq_nonneg q.ε), sq_nonneg q.ε]
  · rw [hR]
    have hh : ((rounds q + 1 : ℕ) : ℝ) ≤ (2^18 * W)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hh (sq_nonneg q.ε)]
  · rw [hR]
    have hh := mul_le_mul hm hN (by positivity) hm0.le
    have hh' : 1024 * 2^18 * W * q.k ≤ (width q : ℝ) * (rounds q + 1 : ℕ) := by
      linarith [mul_nonneg hs.le (show 0 ≤ 1 + v by positivity),
        mul_nonneg (Nat.cast_nonneg q.k : (0:ℝ) ≤ _) hw]
    linarith [mul_le_mul_of_nonneg_right hh' he.le]
  · apply Nat.cast_le (α := ℝ) |>.mp
    rw [Nat.cast_mul]
    apply le_trans _ (show 2^42 * (S * (1+v) + q.k * W) ≤ (calls q : ℝ) from Nat.le_ceil _)
    have hh := mul_le_mul hN' hm' hm0.le (by positivity)
    linarith [mul_nonneg hs.le (show 0 ≤ D by linarith)]

end

end LongTails.Proofs.CorruptionClippedSearch
