import LongTails.Template
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open MeasureTheory

namespace LongTails.Setups.SubmodularMaximization

open OracleTemplate

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable def coord {d : ℕ} (i : Fin d) (x : Point d) : ℝ := EuclideanSpace.proj i x

noncomputable def shift {d : ℕ} (i : Fin d) (t : ℝ) (x : Point d) : Point d :=
  x + t • EuclideanSpace.single i 1

noncomputable def box (d : ℕ) : Set (Point d) := {x | ∀ i, 0 ≤ coord i x ∧ coord i x ≤ 1}

def CoordMonotone {d : ℕ} (f : Point d → ℝ) : Prop :=
  ∀ x y, (∀ i, coord i x ≤ coord i y) → f x ≤ f y

def IsDRSubmodular {d : ℕ} (f : Point d → ℝ) : Prop :=
  ∀ x y, (∀ i, coord i x ≤ coord i y) → ∀ i s t, 0 ≤ s → s ≤ t →
    f (shift i t x) - f (shift i s x) ≥ f (shift i t y) - f (shift i s y)

structure Params where
  d : ℕ
  ε : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p.d → ℝ
  Query p := Point p.d
  Reply p := Point p.d
  Output p := Point p.d
  publicInput p := p
  valid p := 0 < p.ε ∧ p.ε ≤ 1
  admissible p f O :=
    CoordMonotone f ∧ IsDRSubmodular f ∧ f 0 = 0 ∧
    (∀ x, 0 ≤ f x) ∧
    (∀ x, HasGradientAt f (gradient f x) x) ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ ‖x - y‖) ∧
    ∀ history (q : Fin 1 × Point p.d) seed,
      O.answer history q seed = gradient f q.2
  successful p f output P :=
    Measurable output ∧
    ∃ xstar, IsMaxOn f (box p.d) xstar ∧
      ∀ᵐ ω ∂(P : Measure _),
        (1 - Real.exp (-1)) * f xstar - p.ε ≤ f (output ω)

end LongTails.Setups.SubmodularMaximization
