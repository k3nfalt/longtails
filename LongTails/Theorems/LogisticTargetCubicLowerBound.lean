import LongTails.Setups.LogisticTargetCubic
import LongTails.Proofs.LogisticTargetCubic

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetCubicLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetCubic.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1 / Real.sqrt p.ε
  ⌊κ*H/(2^18000*Real.exp (3*2^42))⌋₊

theorem result : NonConvergence LongTails.Setups.LogisticTargetCubic.spec budget := by
  apply lower (row := .cubic) (fun p => budget p (0 : Fin 1))
  intro p hp η hη t ht
  exact cubic_hard hp hη t ht

end OracleTemplate.LogisticTargetCubicLowerBound
