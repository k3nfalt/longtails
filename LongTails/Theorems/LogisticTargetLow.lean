import LongTails.Setups.LogisticTargetLow
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetLow

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetLow.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  if Δ ≤ 1/32 then ⌈1024*κ*Δ⌉₊ else ⌈2144*κ*M⌉₊

theorem result : Convergence LongTails.Setups.LogisticTargetLow.spec budget := by
  apply upper (row := .low) (fun p => budget p (0 : Fin 1))
  intro p hp I
  exact low_hit p hp I

end OracleTemplate.LogisticTargetLow
