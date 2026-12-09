import LongTails.Setups.LogisticTargetRank
import LongTails.Proofs.LogisticTargetExponential

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetRankLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetRank.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  ⌊Real.exp (κ/2^94)/2^18000⌋₊

theorem result : NonConvergence LongTails.Setups.LogisticTargetRank.spec budget := by
  apply lower (row := .rank) (fun p => budget p (0 : Fin 1))
  intro p hp η hη t ht
  exact rank_hard (Or.inl rfl) hp hη t ht

end OracleTemplate.LogisticTargetRankLowerBound
