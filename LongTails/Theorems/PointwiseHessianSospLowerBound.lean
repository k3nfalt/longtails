import LongTails.Setups.PointwiseHessianSosp
import LongTails.Proofs.PointwiseSospHardness

namespace LongTails.Theorems.PointwiseHessianSospLowerBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.PointwiseHessianSosp.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let B := p.L₀ + Real.sqrt p.L₁ * p.δ
  ⌊p.Δ / 2 ^ 500 * max (Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε))
    (B ^ 2 / p.δ ^ 3)⌋₊ + 1

theorem result : NonConvergence LongTails.Setups.PointwiseHessianSosp.spec budget := by
  intro p hp A _ b hb
  apply LongTails.Proofs.PointwiseSospHardness.hard hp A b
  simpa only [budget, div_mul_eq_mul_div] using! hb 0

end LongTails.Theorems.PointwiseHessianSospLowerBound
