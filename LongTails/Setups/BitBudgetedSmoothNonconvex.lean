import LongTails.Template
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace LongTails.Setups.BitBudgetedSmoothNonconvex

open OracleTemplate

structure Params where
  d : ℕ
  B : ℕ
  L : ℝ
  Δ : ℝ
  ε : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

abbrev Message (p : Params) := Fin (2 ^ p.B)

abbrev Encoder (p : Params) := ℝ × Point p → Message p

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → ℝ
  Query p := Point p × Encoder p
  Reply := Message
  Output := Point
  publicInput p := p
  valid p := 0 < p.d ∧ 0 < p.B ∧ 0 < p.L ∧ 0 < p.Δ ∧ 0 < p.ε
  admissible p f O :=
    Differentiable ℝ f ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖) ∧
    (∀ x, f p.x0 - f x ≤ p.Δ) ∧
    (∀ history seed q, O.answer history (0, q) seed = q.2 (f q.1, gradient f q.1))
  successful p f output P :=
    Measurable output ∧ Integrable (fun ω => ‖gradient f (output ω)‖) (P : Measure _) ∧
    (∫ ω, ‖gradient f (output ω)‖ ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.BitBudgetedSmoothNonconvex
