import LongTails.Setups.PointwiseSaddle
import LongTails.Proofs.PointwiseSaddleExecution

namespace LongTails.Theorems.PointwiseSaddle

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.PointwiseSaddle.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let G := Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)
  let M := p.L₀ / p.δ + Real.sqrt p.L₁
  ⌊32768 * p.Δ * max G (M ^ 2 / p.δ)⌋₊ + 2

theorem result : Convergence LongTails.Setups.PointwiseSaddle.spec budget := by
  refine ⟨LongTails.Algorithms.PointwiseSaddle.algorithm, ?_, fun _ _ => trivial⟩
  intro p hp f O hf
  apply LongTails.Proofs.PointwiseSaddleExecution.success hp.1 f O hf (budget p 0)
  have hd := hp.1.2.2.2.1
  simpa only [budget, mul_assoc, mul_max_of_nonneg _ _ hd.le, ← mul_div_assoc,
    LongTails.Proofs.PointwiseSaddleBudget.gradientCost, LongTails.Proofs.PointwiseSaddleBudget.curvatureCost,
    LongTails.Algorithms.PointwiseSaddle.scale] using LongTails.Proofs.PointwiseSaddleBudget.budget_large hp.1

end LongTails.Theorems.PointwiseSaddle
