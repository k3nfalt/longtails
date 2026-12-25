import LongTails.Proofs.StrongGrowthChain
import LongTails.Proofs.StrongGrowthFailure

open MeasureTheory OracleTemplate

namespace LongTails.Proofs.StrongGrowthLower

attribute [-instance] LongTails.Setups.FiniteSumNondualSmoothConvex.pointMeasurableSpace
  LongTails.Setups.FiniteSumNondualSmoothConvex.pointBorelSpace

open StrongGrowthGrid StrongGrowthMask StrongGrowthPulse StrongGrowthFailure
open HighProbabilityTwoPointFailure LongTails.Setups.StrongGrowthConfidence

lemma lower : NonConvergence LongTails.Setups.HighDimensionalStrongGrowthConfidence.spec (fun q _ =>
    let T := q.L * q.Δ / q.ε ^ 2
    ⌊max ((1 + q.B) * T / 2 ^ 53)
      (Real.sqrt T * Real.log (1 / (4 * q.δ)) / (2 ^ 14 * Real.log (1 + 1 / q.B)))⌋₊ + 1) := by
  intro q hv A _ b hb
  have heq : b = fun _ => b 0 := funext fun i => congrArg b (Subsingleton.elim i 0)
  rw [heq]
  let V := q.L * q.Δ
  let T := V / q.ε ^ 2
  let ℓ := Real.log (1 / (4 * q.δ))
  let C := (1 + q.B) * T / 2 ^ 53
  by_cases hc : b 0 ≤ ⌊C⌋₊
  · apply StrongGrowthChain.chain_failure q hv A
    rw [show q.L * q.Δ * (1 + q.B) / (2 ^ 53 * q.ε ^ 2) = C by unfold C T V; ring]
    exact hc
  have hn := Nat.le_of_lt_succ (hb 0)
  change b 0 ≤ ⌊max C (Real.sqrt T * ℓ / (2 ^ 14 * rate q.B))⌋₊ at hn
  rw [max_eq_right (show C ≤ Real.sqrt T * ℓ / (2 ^ 14 * rate q.B) by
    by_contra! h; rw [max_eq_left h.le] at hn; exact hc hn)] at hn
  have hn0 : 0 < b 0 := lt_of_le_of_lt (Nat.zero_le _) (lt_of_not_ge hc)
  have hr := (Nat.le_floor_iff' hn0.ne').mp hn
  have hb0 : (0 : ℝ) < b 0 := by exact_mod_cast hn0
  obtain ⟨hL, hB, hε, hδ, hδ1, hreg, hd⟩ := hv
  have hV : 0 < V := lt_of_lt_of_le (by positivity) hreg
  have hΔ : 0 < q.Δ := pos_of_mul_pos_right hV hL.le
  have hs : 0 < q.B := by
    by_contra! h
    simp [rate, le_antisymm h hB] at hr
    omega
  have ha : 0 < rate q.B := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hl : 0 < ℓ := Real.log_pos ((lt_div_iff₀ (by positivity)).mpr (by linarith))
  let M := ⌊Real.sqrt V / (16 * q.ε)⌋₊
  have hsq := Real.sq_sqrt hV.le
  have hbig : 256 ≤ Real.sqrt V / (16 * q.ε) := by
    rw [le_div_iff₀ (by positivity)]
    change 2 ^ 26 * q.ε ^ 2 ≤ V at hreg
    nlinarith [Real.sqrt_nonneg V, sq_pos_of_pos hε]
  have hfloor : (M : ℝ) ≤ Real.sqrt V / (16 * q.ε) := Nat.floor_le (by positivity)
  have hfl : Real.sqrt V / (16 * q.ε) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
  have hm : 176 ≤ M := by exact_mod_cast (show (176 : ℝ) ≤ M by linarith)
  have hm' : 0 < (M : ℝ) := by linarith
  have hmax := (le_div_iff₀ (by positivity)).mp hfloor
  have hmin : Real.sqrt V ≤ 32 * M * q.ε := by
    have := (div_lt_iff₀ (by positivity)).mp hfl
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ M by linarith) hε.le]
  have hsize : (16 * M * q.ε) ^ 2 ≤ V := by
    rw [← hsq]
    apply pow_le_pow_left₀ (by positivity) _ 2
    linarith
  let P := q.Δ / (16 * q.ε)
  let H := 8 * M * q.ε
  have hP : 0 < P := by unfold P; positivity
  have hH : 0 < H := by unfold H; positivity
  have hsm : 2 * M * H ≤ q.L * P := by
    unfold P H
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    unfold V at hsize
    nlinarith
  have hgap : 2 * (P * H * (1 / M)) ≤ q.Δ := by
    unfold P H
    exact le_of_eq (by field_simp; ring)
  have hacc : q.ε < H * (1 / (4 * M)) := by unfold H; field_simp; linarith
  have hN : 352 * b 0 * rate q.B ≤ M * ℓ := by
    rw [le_div_iff₀ (by positivity), show Real.sqrt T = Real.sqrt V / q.ε by
      rw [show T = V / q.ε ^ 2 from rfl, Real.sqrt_div hV.le, Real.sqrt_sq hε.le],
      div_mul_eq_mul_div, le_div_iff₀ hε] at hr
    apply le_of_mul_le_mul_right _ hε
    nlinarith only [hr, mul_le_mul_of_nonneg_right hmin hl.le,
      show 0 ≤ (M : ℝ) * ℓ * q.ε by positivity]
  have hd0 : 0 < q.d := by
    have : (0 : ℝ) < q.d := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast this
  have he := unitVector_norm q.d hd0
  obtain ⟨i, hi⟩ := failure q ⟨hL, hB, hε, hδ, hδ1, hreg, hd⟩ A (b 0) hP hH hs he hm
    (Nat.ceil_pos.mpr hl) hsm hacc (Nat.le_ceil ℓ) hN
  exact ⟨_, _, admissible q hP hH hs he (by linarith) i hsm hgap, hi⟩

end LongTails.Proofs.StrongGrowthLower
