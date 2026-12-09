import LongTails.Setups.LogisticTargetLarge
import LongTails.Proofs.LogisticTargetLarge

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetLargeLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetLarge.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1 / Real.sqrt p.ε
  ⌊κ*H/Real.exp (10^34)⌋₊

theorem result : NonConvergence LongTails.Setups.LogisticTargetLarge.spec budget := by
  apply lower (row := .large) (fun p => budget p (0 : Fin 1))
  intro p hp η hη t ht
  exact large_hard hp hp.2.2.2.1 hp.2.2.2.2.2 hη t ht

end OracleTemplate.LogisticTargetLargeLowerBound
