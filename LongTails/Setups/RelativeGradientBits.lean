import LongTails.Setups.BitBudgetedSmoothNonconvex
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Nat.Log

open MeasureTheory OracleTemplate

namespace LongTails.Setups.RelativeGradientBits

structure Params extends BitBudgetedSmoothNonconvex.Params where
  ρ : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

abbrev Word (p : Params) := Fin (2 ^ p.B)

abbrev Query (p : Params) := Point p × (Point p × ℝ → ℝ × Point p → Word p)

abbrev Reply (p : Params) := (Point p × ℝ) × Word p

noncomputable def answer (p : Params) (f H : Point p → ℝ)
    (g : Point p → Point p) (q : Query p) : Reply p :=
  ((g q.1, H q.1), q.2 (g q.1, H q.1) (f q.1, gradient f q.1))

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → ℝ
  Query := Query
  Reply := Reply
  Output := Point
  publicInput p := p
  valid p := BitBudgetedSmoothNonconvex.spec.valid p.toParams ∧ 0 < p.ρ ∧ p.ρ ≤ 1
  admissible p f O :=
    Differentiable ℝ f ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖) ∧
    (∀ x, f p.x0 - f x ≤ p.Δ) ∧
    ∃ (H : Point p → ℝ) (g : Point p → Point p),
      (∀ x, HasGradientAt H (g x) x) ∧
      (∀ x y, ‖g x - g y‖ ≤ p.L * ‖x - y‖) ∧
      (∀ x y, ‖((2 : ℝ) • gradient f x - g x) - ((2 : ℝ) • gradient f y - g y)‖ ≤
        p.L * ‖x - y‖) ∧
      BddBelow (Set.range H) ∧ BddBelow (Set.range fun x => 2 * f x - H x) ∧
      (∀ x, ‖g x - gradient f x‖ ^ 2 ≤ (1 - p.ρ) * ‖gradient f x‖ ^ 2) ∧
      (∀ history seed q, O.answer history (0, q) seed = answer p f H g q)
  successful p := BitBudgetedSmoothNonconvex.spec.successful p.toParams

end LongTails.Setups.RelativeGradientBits
