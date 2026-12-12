import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open scoped Real RealInnerProductSpace

namespace LongTails.Setups.RelativeErrorMonotone

open OracleTemplate MeasureTheory

structure Params where
  d : ℕ
  L : ℝ
  R : ℝ
  α : ℝ
  γ : ℝ
  ε : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d)
  Query p := EuclideanSpace ℝ (Fin p.d)
  Reply p := EuclideanSpace ℝ (Fin p.d)
  Output p := EuclideanSpace ℝ (Fin p.d)
  publicInput p := p
  valid p :=
    let c := Real.sqrt (1 - p.α ^ 2)
    let n := ⌊(c * p.L * p.R / (64 * p.ε)) ^ p.γ⌋₊ + 1
    let M := ⌈67108864 * (n : ℝ) ^ 8 / (p.α * c) ^ 2⌉₊
    0 < p.L ∧ 0 < p.R ∧ 0 < p.α ∧ p.α < 1 ∧ 0 < p.ε ∧
      64 * p.ε ≤ c * p.L * p.R ∧ n * M * (4 * n + 2) ≤ p.d ∧
      p.γ = π / (2 * Real.arccos p.α)
  admissible p F oracle :=
    (∀ x y, 0 ≤ ⟪F x - F y, x - y⟫) ∧
    (∀ x y, ‖F x - F y‖ ≤ p.L * ‖x - y‖) ∧
    (∃ u, F u = 0 ∧ ‖u‖ ≤ p.R) ∧
    ∃ G : EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d),
      (∀ x, ‖G x - F x‖ ≤ p.α * ‖F x‖) ∧
      ∀ h seed x, oracle.answer h (0, x) seed = G x
  successful p F output P :=
    Integrable (fun ω => ‖F (output ω)‖) (P : Measure _) ∧
    (∫ ω, ‖F (output ω)‖ ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.RelativeErrorMonotone
