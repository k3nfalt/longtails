import LongTails.Setups.LogisticTargetLow
import LongTails.Proofs.LogisticTargetLower

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetLowLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetLow.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  ⌊κ*Δ*M/2^42⌋₊

theorem result : NonConvergence LongTails.Setups.LogisticTargetLow.spec budget := by
  apply lower (row := .low) (fun p => budget p (0 : Fin 1))
  intro p hp η hη t ht
  exact practical hp hη t ht

end OracleTemplate.LogisticTargetLowLowerBound
