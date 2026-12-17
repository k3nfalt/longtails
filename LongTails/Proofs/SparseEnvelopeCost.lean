import LongTails.Algorithms.SparseEnvelope
import Mathlib.Tactic

namespace LongTails.Proofs.SparseEnvelope

open LongTails.Algorithms.SparseEnvelope

lemma prefix_cost_bound {C : ℕ → ℕ} {s M : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1)
    (hM : 0 ≤ M) (h : ∀ i, (C i : ℝ) * s ^ i ≤ M) (n : ℕ) :
    (1 - s) * ((prefixCost C n : ℝ) * s ^ n) ≤ M := by
  induction n with
  | zero => simpa [prefixCost] using hM
  | succ n ih =>
    rw [prefixCost, Nat.cast_add, pow_succ]
    have h1 := mul_le_mul_of_nonneg_left (h n)
      (mul_nonneg hs (sub_nonneg.mpr hs1))
    have h2 := mul_le_mul_of_nonneg_left ih hs
    linarith only [h1, h2, mul_nonneg hM (sq_nonneg (1 - s))]

lemma cost_weight {B : ℕ} (hB : 1 ≤ B) :
    let s := 1 - 1 / (2 * (B : ℝ))
    0 ≤ s ∧ s ≤ 1 ∧ 1 / 2 ≤ s ^ B := by
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hp : 0 < (B : ℝ) := by linarith
  have h : 1 / (2 * (B : ℝ)) ≤ 1 := by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  refine ⟨by linarith, sub_le_self _ (by positivity), ?_⟩
  have hbern := one_add_mul_le_pow (show -2 ≤ -(1 / (2 * (B : ℝ))) by linarith) B
  rw [← sub_eq_add_neg, show 1 + (B : ℝ) * -(1 / (2 * (B : ℝ))) = 1 / 2 by
    field_simp
    ring] at hbern
  exact hbern

lemma weighted_cost {B : ℕ} (hB : 1 ≤ B) (d : ℕ) :
    ∀ m, (cost B d m : ℝ) * (1 - 1 / (2 * (B : ℝ))) ^ m ≤ (4 * (B : ℝ)) ^ d := by
  let s := 1 - 1 / (2 * (B : ℝ))
  obtain ⟨hs, hs1, hpow⟩ := cost_weight hB
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  induction d with
  | zero =>
    intro m
    simpa [cost] using pow_le_one₀ hs hs1 (n := m)
  | succ d ih =>
    intro m
    have hp := prefix_cost_bound hs hs1 (by positivity) ih (B + m)
    have hid : 1 - s = 1 / (2 * (B : ℝ)) := by unfold s; ring
    change (1 - s) * ((prefixCost (cost B d) (B + m) : ℝ) * s ^ (B + m)) ≤ _ at hp
    rw [hid, one_div, inv_mul_le_iff₀ (by positivity), pow_add] at hp
    have hx := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ (prefixCost (cost B d) (B + m) : ℝ) * s ^ m by
        have : 0 ≤ s := hs
        positivity)
    change (prefixCost (cost B d) (B + m) : ℝ) * s ^ m ≤ _
    rw [pow_succ]
    linarith only [hp, hx]

lemma recovery_cost {B : ℕ} (hB : 1 ≤ B) (d : ℕ) :
    recoveryCost B d ≤ 2 * (4 * B) ^ d := by
  induction d with
  | zero => simp [recoveryCost]
  | succ d ih =>
    have h := weighted_cost hB (d + 1) 0
    rw [pow_zero, mul_one] at h
    have hnat : cost B (d + 1) 0 ≤ (4 * B) ^ (d + 1) := by exact_mod_cast h
    have hstep : 2 * (4 * B) ^ d ≤ (4 * B) ^ (d + 1) := by
      rw [pow_succ, mul_comm 2]
      exact Nat.mul_le_mul_left _ (by omega)
    rw [recoveryCost]
    omega

end LongTails.Proofs.SparseEnvelope
