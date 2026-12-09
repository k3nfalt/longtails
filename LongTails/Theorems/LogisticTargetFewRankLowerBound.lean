import LongTails.Setups.LogisticTargetFewRank
import LongTails.Proofs.LogisticTargetExponential

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetFewRankLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetFewRank.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  ⌊Real.exp (κ/2^94)/2^18000⌋₊

theorem result : NonConvergence LongTails.Setups.LogisticTargetFewRank.spec budget := by
  apply lower (row := .fewRank) (fun p => budget p (0 : Fin 1))
  intro p hp η hη t ht
  exact rank_hard (Or.inr rfl) hp hη t ht

end OracleTemplate.LogisticTargetFewRankLowerBound
