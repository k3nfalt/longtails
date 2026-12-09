import LongTails.Setups.LogisticTargetMiddle
import LongTails.Proofs.LogisticTargetExponential

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetMiddleLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetMiddle.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let L := Real.log (1 / Real.sqrt p.ε)
  ⌊Real.exp (L/2)/2^18000⌋₊

theorem result : NonConvergence LongTails.Setups.LogisticTargetMiddle.spec budget := by
  apply lower (row := .middle) (fun p => budget p (0 : Fin 1))
  intro p hp η hη t ht
  exact middle_hard hp hη t ht

end OracleTemplate.LogisticTargetMiddleLowerBound
