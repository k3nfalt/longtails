import LongTails.Setups.SeparatorLogisticGD
import LongTails.Proofs.SeparatorLogisticGDShortPoint
import LongTails.TemplateLowerBound

namespace LongTails.Theorems.SeparatorLogisticGDTwoClusterLowerBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.SeparatorLogisticGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := p.R ^ 2 / p.γ ^ 2
  if 8 ≤ (p.n : ℕ) ∧ 2 ≤ (p.d : ℕ) ∧ 16 ≤ c then
    max ⌊p.n * Real.sqrt c / 8⌋₊
      ⌊3 * p.n * c * (Real.log ((p.n - 3) / 2) - p.η * p.R ^ 2 / p.n) / (16 * p.η * p.R ^ 2)⌋₊
  else 0

theorem result : NonConvergence LongTails.Setups.SeparatorLogisticGD.spec budget :=
  LongTails.Proofs.SeparatorLogisticGDShortPoint.nonConvergence

end LongTails.Theorems.SeparatorLogisticGDTwoClusterLowerBound
