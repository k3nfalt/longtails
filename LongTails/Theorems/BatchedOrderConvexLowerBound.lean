import LongTails.TemplateLowerBound
import LongTails.Setups.BatchedOrderConvexLower
import LongTails.Proofs.BatchedOrderLowerBudget

namespace LongTails.Theorems.BatchedOrderConvexLowerBound

open OracleTemplate LongTails.Setups.BatchedOrderConvexLower
open LongTails.Proofs

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → NatWithMinusOne) := fun p _ =>
  let a := 1 - (p.r : ℝ)
  (if 256 * p.ε * (p.B : ℝ) ^ a ≤ p.G * p.R then p.N else
    ⌊(p.G * p.R / (16 * p.ε)) ^ max (2 : ℝ) a⁻¹ * Real.log (1 / (2 * p.δ))⌋₊ : ℕ)

theorem result : NonConvergence LongTails.Setups.BatchedOrderConvexLower.spec budget := by
  intro p hp A _ b hb
  simp only [budget, Nat.cast_le] at hb
  change Fin 1 → ℕ at b
  obtain ⟨hreg, hδ, he⟩ := hp
  have hqr : p.model.q⁻¹.toReal = p.r := by simp [LongTails.Setups.BatchedOrderConvex.Params.q]
  by_cases hc : 256 * p.ε * (p.B : ℝ) ^ (1 - p.model.q⁻¹.toReal) ≤ p.G * p.R
  · exact BatchedOrderCap.capped_failure p.model hreg hδ
      (he.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) p.R.coe_nonneg)) hc A b
  · have hn := hb (0 : Fin 1)
    simp only [← hqr, hc, ↓reduceIte] at hn
    have hlog : 0 ≤ Real.log (1 / (2 * p.δ)) := by
      have hd := hreg.2.2.2.2.2.2.2.1
      exact Real.log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith))
    have hbase : 0 ≤ p.G * p.R / (16 * p.ε) := by
      have hG := hreg.2.2.2.1
      have hε := hreg.2.2.2.2.2.2.1
      positivity
    have hn' := (Nat.cast_le.mpr hn).trans (Nat.floor_le (mul_nonneg (Real.rpow_nonneg hbase _) hlog))
    rw [show b = fun _ => b 0 from funext fun i => congrArg b (Subsingleton.elim i 0)]
    exact BatchedOrderLowerBudget.statistical_failure p.model hreg hδ he (b 0) hn' A

end LongTails.Theorems.BatchedOrderConvexLowerBound
