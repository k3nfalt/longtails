import LongTails.Setups.SeparableLogisticStepPolicy
import LongTails.Algorithms.SeparableLogisticNormalizedStep
import LongTails.Proofs.SeparableLogisticNormalizedStep

open LongTails.Setups.SeparableLogisticStepPolicy
open LongTails.Algorithms.SeparableLogisticNormalizedStep
open LongTails.Proofs.SeparableLogisticNormalizedStep

namespace OracleTemplate.SeparableLogisticNormalizedStep

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticStepPolicy.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ => ⌊(p.R / p.γ) ^ 2⌋₊ + 1

theorem result : Convergence LongTails.Setups.SeparableLogisticStepPolicy.spec budget :=
  ⟨normalizedGd, fun p hp D O hO =>
    Filter.Eventually.of_forall fun ω => output_success p hp D O hO ω.1 ω.2,
    fun p _ => ⟨policy p, rfl⟩⟩

end OracleTemplate.SeparableLogisticNormalizedStep
