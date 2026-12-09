import LongTails.Setups.LogisticTargetFewSamples
import LongTails.Proofs.LogisticTargetExponential

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetFewSamplesLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetFewSamples.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  ⌊Real.exp ((p.n : ℝ)/2^94)/2^18000⌋₊

theorem result : NonConvergence LongTails.Setups.LogisticTargetFewSamples.spec budget := by
  apply lower (row := .fewSamples) (fun p => budget p (0 : Fin 1))
  intro p hp η hη t ht
  exact few_samples_hard hp hη t ht

end OracleTemplate.LogisticTargetFewSamplesLowerBound
