import LongTails.Setups.RelativeMonotoneEquations
import LongTails.Algorithms.FractionalMonotone
import LongTails.Proofs.FractionalExecution

namespace LongTails.Theorems.FractionalMonotone

open OracleTemplate LongTails.Algorithms.Fractional LongTails.Proofs.Fractional
open scoped Real

noncomputable def budget : (let S := LongTails.Setups.RelativeMonotoneEquations.spec;
    S.Params → Fin S.numOracles → ℕ) := fun P _ =>
  let T := 64 * P.L * P.R / ((1 - P.α) ^ 2 * P.ε)
  let s := 1 + Real.log T
  let p := (1 - 1 / s) / P.γ
  if P.L * P.R ≤ P.ε then 0 else ⌈(T * s ^ 2) ^ (1 / p)⌉₊

theorem result : Convergence LongTails.Setups.RelativeMonotoneEquations.spec budget := by
  refine ⟨fun P =>
    let T := 64 * P.L * P.R / ((1 - P.α) ^ 2 * P.ε)
    let s := 1 + Real.log T
    let p := (1 - 1 / s) / P.γ
    let b := (1 - P.α) / s
    algorithm P (budget P 0) p (b / (2 * P.L)), ?_, fun _ _ => trivial⟩
  intro P hv F O hO
  dsimp only [LongTails.Setups.RelativeMonotoneEquations.spec, id]
  intro ω
  let T := 64 * P.L * P.R / ((1 - P.α) ^ 2 * P.ε)
  let s := 1 + Real.log T
  let p := (1 - 1 / s) / P.γ
  let b := (1 - P.α) / s
  let η := b / (2 * P.L)
  change ‖F (execute O (algorithm P (budget P 0) p η) (budget P) () ω.2)‖ ≤ P.ε
  by_cases h : P.L * P.R ≤ P.ε
  · have eq : budget P = fun _ => 0 := by funext i; simp [budget, h]
    rw [eq]
    exact initial hv h O hO p η ω.2
  · have eq : budget P = fun _ => ⌈(T * s ^ 2) ^ (1 / p)⌉₊ := by
      funext i
      simp only [budget, ite_eq_right h, T, s, p]
    rw [eq]
    exact certified hv (tune hv (lt_of_not_ge h)) O hO ω.2

end LongTails.Theorems.FractionalMonotone
