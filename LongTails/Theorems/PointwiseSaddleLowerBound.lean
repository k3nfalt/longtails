import LongTails.Setups.PointwiseSaddle
import LongTails.TemplateLowerBound
import LongTails.Proofs.PointwiseSaddleLower

namespace LongTails.Theorems.PointwiseSaddleLowerBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.PointwiseSaddle.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let G := Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)
  let M := p.L₀ / p.δ + Real.sqrt p.L₁
  ⌊p.Δ * max G (M ^ 2 / p.δ) / 2 ^ 190⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.PointwiseSaddle.spec budget := by
  intro p hp A _ b hb
  apply LongTails.Proofs.PointwiseSaddleLower.failure hp A b
  have hd := hp.1.2.2.2.1
  have h := hb 0
  simp only [budget, mul_max_of_nonneg _ _ hd.le, ← mul_div_assoc] at h
  have hg := LongTails.Proofs.PointwiseSaddleBudget.gradient_pos hp.1
  have hc := LongTails.Proofs.PointwiseSaddleBudget.curvature_pos hp.1
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 190)).mp
  exact (Nat.cast_le.mpr (Nat.le_of_lt_succ h)).trans (Nat.floor_le (by positivity))

end LongTails.Theorems.PointwiseSaddleLowerBound
