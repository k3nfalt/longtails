import LongTails.Template
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory

namespace LongTails.Setups.HolderSmoothNonconvex

open OracleTemplate

structure Params where
  d : ℕ
  H : ℝ
  ν : ℝ
  Δ : ℝ
  ε : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → ℝ
  Query := Point
  Reply p := ℝ × Point p
  Output := Point
  publicInput p := p
  valid p := 0 < p.H ∧ 0 < p.ν ∧ p.ν ≤ 1 ∧ 0 ≤ p.Δ ∧ 0 < p.ε
  admissible p f O :=
    (∀ x, HasGradientAt f (gradient f x) x) ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.H * ‖x - y‖ ^ p.ν) ∧
    (∀ x, f p.x0 - f x ≤ p.Δ) ∧
    (∀ history seed x, O.answer history (0, x) seed = (f x, gradient f x))
  successful p f output P :=
    Measurable output ∧ Integrable (fun ω => ‖gradient f (output ω)‖) (P : Measure _) ∧
    (∫ ω, ‖gradient f (output ω)‖ ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.HolderSmoothNonconvex
