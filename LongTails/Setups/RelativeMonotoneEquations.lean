import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open scoped Real RealInnerProductSpace

namespace LongTails.Setups.RelativeMonotoneEquations

open OracleTemplate

structure Params where
  d : ℕ
  L : ℝ
  R : ℝ
  α : ℝ
  γ : ℝ
  ε : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → Point p
  Query p := Point p
  Reply p := Point p
  Output p := Point p
  publicInput := id
  valid p := 0 < p.L ∧ 0 ≤ p.R ∧ 0 ≤ p.α ∧ p.α < 1 ∧ 0 < p.ε ∧
    p.γ = π / (2 * Real.arccos p.α)
  admissible p F oracle :=
    (∀ x y, 0 ≤ ⟪F x - F y, x - y⟫) ∧
    (∀ x y, ‖F x - F y‖ ≤ p.L * ‖x - y‖) ∧
    (∃ z, F z = 0 ∧ ‖z‖ ≤ p.R) ∧
    ∀ history x seed, ‖oracle.answer history (0, x) seed - F x‖ ≤ p.α * ‖F x‖
  successful p F output _ := ∀ ω, ‖F (output ω)‖ ≤ p.ε

end LongTails.Setups.RelativeMonotoneEquations
