import LongTails.Proofs.RelativeSharpExposure
import LongTails.Setups.RelativeSharpHighDimensional

namespace LongTails.Proofs.RelativeSharpBudget

open RelativeSharpFacet RelativeSharpExposure SharpChainGeometry SharpChainLowerBound

variable {α β D ε : ℝ} {k : ℕ} (T : Tuning α β)

include T in
lemma terminal (hD : 0 < D) (he : 0 < ε) (heD : 16 * ε ≤ D)
    (hk : (k:ℝ) ≤ Real.log (D / ε) / (1024 * β ^ 2)) :
    6 * ε ≤ gap (16 * β) D k := by
  have hb := T.hβ
  have ht := (le_div_iff₀ (by positivity : 0 < 1024 * β ^ 2)).mp hk
  have hq : (16 * β) ^ 2 ≤ 1 / 2 := by nlinarith [T.hsmall, T.hα]
  have hp := pow_lower _ (sq_nonneg _) hq k
  have hs : ε / D ≤ Real.exp (-(2 * (16 * β) ^ 2 * k)) ^ 2 := by
    rw [← Real.exp_nat_mul]
    apply (Real.log_le_iff_le_exp (by positivity)).mp
    rw [Real.log_div he.ne' hD.ne']
    rw [Real.log_div hD.ne' he.ne'] at ht
    push_cast
    linarith
  have hh : 4 * ε ≤ D * Real.exp (-(2 * (16 * β) ^ 2 * k)) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow D]
    have h := (div_le_iff₀ hD).mp hs
    nlinarith [mul_le_mul_of_nonneg_left h hD.le]
  apply le_of_sq_le_sq _ (gap_pos _ _ (by linarith) hD k).le
  rw [gap_sq _ _ (by linarith)]
  have h := mul_le_mul_of_nonneg_left hh hD.le
  nlinarith [mul_le_mul_of_nonneg_left hp (sq_nonneg D)]

lemma width {d : ℕ} (hD : 0 < D) (he : 0 < ε) (hb : 0 < β)
    (hd : let n := ⌊Real.log (D / ε) / (1024 * β ^ 2)⌋₊ + 1
          n * ⌈4096 * (n + 1 : ℝ) ^ 2 * (D / (ε * β ^ 3)) ^ 2⌉₊ ≤ d)
    (hk : k ≤ ⌊Real.log (D / ε) / (1024 * β ^ 2)⌋₊) :
    ∃ b : ℕ, (k + 1) * b ≤ d ∧ 0 < b ∧
      8 * (((k + 1 : ℕ):ℝ) + 1) ^ 2 ≤ tol β ε D ^ 2 * b / 2 := by
  let n := ⌊Real.log (D / ε) / (1024 * β ^ 2)⌋₊ + 1
  let v := 4096 * (n + 1 : ℝ) ^ 2 * (D / (ε * β ^ 3)) ^ 2
  have hkn : k + 1 ≤ n := Nat.succ_le_succ hk
  refine ⟨⌈v⌉₊, (Nat.mul_le_mul_right _ hkn).trans hd, Nat.ceil_pos.mpr (by unfold v; positivity), ?_⟩
  have h : ((k + 1:ℕ):ℝ) ≤ n := by exact_mod_cast hkn
  calc
    _ ≤ 8 * (n + 1 : ℝ) ^ 2 := by gcongr
    _ = tol β ε D ^ 2 * v / 2 := by unfold tol v; field_simp; ring
    _ ≤ _ := by gcongr; exact Nat.le_ceil _

end LongTails.Proofs.RelativeSharpBudget
