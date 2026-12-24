import LongTails.TemplateLowerBound
import LongTails.Setups.SeparableLogisticStepPolicy
import LongTails.Proofs.SeparableLogisticTelescopingChain

open LongTails.Setups.SeparableLogisticStepPolicy
open LongTails.Proofs.SeparableLogisticTelescopingChain

namespace OracleTemplate.SeparableLogisticStepPolicyLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticStepPolicy.spec; S.Params → Fin S.numOracles → ℕ) :=
  fun p _ =>
    let κ := (p.R / p.γ) ^ 2
    let M := min (p.n : ℕ) ⌊1 / (4 * p.ε)⌋₊
    let q := max 1 ⌊(κ / (2 * Real.log M)) ^ (1 / 3 : ℝ)⌋₊
    min p.d (max (min ⌊κ / (5 * q ^ 2)⌋₊ (⌈q * Real.log (1 + M / q)⌉₊ - 1))
      (min (⌊κ⌋₊ - 2) (Nat.log (⌈κ⌉₊ + 1) M)))

theorem result : NonConvergence LongTails.Setups.SeparableLogisticStepPolicy.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η, rfl⟩ := hA
  obtain ⟨D, hD⟩ := budget_instance p hp η _ (b (0 : Fin 1)) (hb (0 : Fin 1))
  exact ⟨D, exactOracle D.val, fun _ _ _ => rfl, fails D η b hD⟩

end OracleTemplate.SeparableLogisticStepPolicyLowerBound
