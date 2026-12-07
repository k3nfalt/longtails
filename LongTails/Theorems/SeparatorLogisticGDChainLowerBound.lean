import LongTails.Setups.SeparatorLogisticGD
import LongTails.Proofs.SeparatorLogisticGDChain
import LongTails.TemplateLowerBound

namespace LongTails.Theorems.SeparatorLogisticGDChainLowerBound

open OracleTemplate

noncomputable def budget : (let S := LongTails.Setups.SeparatorLogisticGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := p.R ^ 2 / p.γ ^ 2
  let M := max 1 ⌈60 * p.n * Real.log (p.n * c) / (p.η * p.R ^ 2)⌉₊
  let m := (p.n : ℕ) / M
  if 1024 ≤ c ∧ c ≤ 4 ^ (p.d : ℕ) ∧ c ≤ 2 ^ m then ⌊m * c / 2 ^ 14⌋₊ else 0

theorem result : NonConvergence LongTails.Setups.SeparatorLogisticGD.spec budget :=
  LongTails.Proofs.SeparatorLogisticGDChain.nonConvergence

end LongTails.Theorems.SeparatorLogisticGDChainLowerBound
