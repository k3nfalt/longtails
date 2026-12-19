import LongTails.Template
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function

open MeasureTheory

namespace LongTails.Setups.FunctionalConstraintConvex

open OracleTemplate

structure Params where
  E : Type u
  [normedE : NormedAddCommGroup E]
  [linearE : InnerProductSpace ℝ E]
  [completeE : CompleteSpace E]
  [measurableE : MeasurableSpace E]
  L : ℝ
  R : ℝ
  ε : ℝ
  x0 : E

attribute [instance] Params.normedE Params.linearE Params.completeE Params.measurableE

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := (p.E → ℝ) × (p.E → ℝ)
  Query p := p.E
  Reply p := p.E × p.E × ℝ
  Output p := p.E
  publicInput p := p
  valid p := 1 ≤ p.L ∧ 0 ≤ p.R ∧ 0 < p.ε ∧ p.ε ≤ 1
  admissible p I O :=
    ConvexOn ℝ Set.univ I.1 ∧ ConvexOn ℝ Set.univ I.2 ∧
    (∀ x, HasGradientAt I.1 (gradient I.1 x) x) ∧
    (∀ x, HasGradientAt I.2 (gradient I.2 x) x) ∧
    (∀ x y, ‖gradient I.1 x - gradient I.1 y‖ ≤ p.L * ‖x - y‖) ∧
    (∀ x y, ‖gradient I.2 x - gradient I.2 y‖ ≤ ‖x - y‖) ∧
    (∀ x, ‖gradient I.2 x‖ ≤ 1) ∧
    (∀ x y, |I.2 x - I.2 y| ≤ ‖x - y‖) ∧
    (∀ x, |I.2 x| ≤ p.L) ∧
    (∃ xstar, IsMinOn I.1 Set.univ xstar ∧ I.2 xstar ≤ 0 ∧
      ‖p.x0 - xstar‖ ≤ p.R) ∧
    (∃ xfeas, I.2 xfeas ≤ -p.ε) ∧
    ∀ history (q : Fin 1 × p.E) seed,
      O.answer history q seed = (gradient I.1 q.2, gradient I.2 q.2, I.2 q.2)
  successful p I output P :=
    Measurable output ∧
    ∃ xstar, IsMinOn I.1 Set.univ xstar ∧
      Integrable (fun ω => I.1 (output ω) - I.1 xstar) (P : Measure _) ∧
      (∫ ω, I.1 (output ω) - I.1 xstar ∂(P : Measure _)) ≤ p.ε ∧
      ∀ᵐ ω ∂(P : Measure _), I.2 (output ω) ≤ p.ε

end LongTails.Setups.FunctionalConstraintConvex
