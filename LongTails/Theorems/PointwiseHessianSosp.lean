import LongTails.Setups.PointwiseHessianSosp
import LongTails.Proofs.PointwiseSospExecution

namespace LongTails.Theorems.PointwiseHessianSosp

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.PointwiseHessianSosp.spec;
    S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let B := p.L₀ + Real.sqrt p.L₁ * p.δ
  ⌊8000000 * p.Δ * max (Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε))
    (B ^ 2 / p.δ ^ 3)⌋₊ + 2

theorem result : Convergence LongTails.Setups.PointwiseHessianSosp.spec budget := by
  refine ⟨LongTails.Algorithms.PointwiseHessianSosp.algorithm, ?_, fun _ _ => trivial⟩
  intro p hp f O hf
  exact LongTails.Proofs.PointwiseSospExecution.success hp.1 f O hf _
    (LongTails.Proofs.PointwiseSospComplexity.large hp.1)

end LongTails.Theorems.PointwiseHessianSosp
