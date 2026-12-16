import LongTails.Template
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function

open MeasureTheory

namespace LongTails.Setups.MultiObjectiveStationarity

open OracleTemplate

structure Params where
  E : Type u
  [normedE : NormedAddCommGroup E]
  [linearE : InnerProductSpace ℝ E]
  [completeE : CompleteSpace E]
  [measurableE : MeasurableSpace E]
  m : ℕ
  [nonzeroM : NeZero m]
  L : ℝ
  Δ : ℝ
  ε : ℝ
  x0 : E

attribute [instance] Params.normedE Params.linearE Params.completeE
  Params.measurableE Params.nonzeroM

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Fin p.m → p.E → ℝ
  Query p := p.E
  Reply p := Fin p.m → p.E
  Output p := p.E
  publicInput p := p
  valid p := 0 < p.L ∧ 0 ≤ p.Δ ∧ 0 < p.ε
  admissible p F O :=
    (∀ i, ConvexOn ℝ Set.univ (F i) ∧
      (∀ x, HasGradientAt (F i) (gradient (F i) x) x) ∧
      (∀ x y, ‖gradient (F i) x - gradient (F i) y‖ ≤ p.L * ‖x - y‖)) ∧
    (∃ lower : ℝ, (∀ i x, lower ≤ F i x) ∧ (∀ i, F i p.x0 - lower ≤ p.Δ)) ∧
    ∀ history (q : Fin 1 × p.E) seed,
      O.answer history q seed = fun i => gradient (F i) q.2
  successful p F output P :=
    Measurable output ∧
    ∃ w : Fin p.m → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
      ∀ᵐ ω ∂(P : Measure _),
        ‖∑ i, w i • gradient (F i) (output ω)‖ ≤ p.ε

end LongTails.Setups.MultiObjectiveStationarity
