import LongTails.Setups.SeparatorLogisticGD
import LongTails.Proofs.SeparatorLogisticGDPlanar

open OracleTemplate

namespace LongTails.Theorems.SeparatorLogisticGDUpperBound

open LongTails.Setups.SeparatorLogisticGD LongTails.Proofs.SeparatorLogisticGDUpper
  LongTails.Proofs.SeparatorLogisticGDPlanar

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := p.R ^ 2 / p.γ ^ 2
  let s := p.η * p.R ^ 2
  let ℓ := Real.log (2 * Real.exp 1 * p.n)
  let F := 2 * p.n * c + 8 * p.n * c * ℓ / s
  let P := 8 * p.n * √c + 16 * p.n * c * (4 * ℓ + Real.log (s + 8 * p.n * c) + 20) / s +
    17 * c * Real.log (1 + 8 * c) + 1
  ⌊if (p.d : ℕ) = 2 then min F P else F⌋₊

theorem result : Convergence spec budget :=
  ⟨fun p => gd p, fun p hp z O hO => Filter.Eventually.of_forall fun ω => by
    by_cases hd : (p.d : ℕ) = 2
    · have h : budget p = fun _ => ⌊min (folk p) (planar p)⌋₊ := by
        funext _; simp only [budget, hd, ↓reduceIte]; rfl
      rw [h]
      exact planar_separates p hp.1 hp.2.1 z O hO ω.1 ω.2 hd
    · have h : budget p = fun _ => ⌊2 * p.n * (p.R ^ 2 / p.γ ^ 2) +
          8 * p.n * (p.R ^ 2 / p.γ ^ 2) * Real.log (2 * Real.exp 1 * p.n) / (p.η * p.R ^ 2)⌋₊ := by
        funext _; simp only [budget, hd, ↓reduceIte]
      rw [h]
      exact separates_at_budget p hp.1 hp.2.1 z O hO ω.1 ω.2,
    fun _ _ => rfl⟩

end LongTails.Theorems.SeparatorLogisticGDUpperBound
