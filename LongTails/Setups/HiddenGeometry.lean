import LongTails.Template
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Matrix OracleTemplate MeasureTheory

namespace LongTails.Setups.HiddenGeometry

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev MetricMatrix (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

structure Public where
  d : ℕ
  R : ℝ
  ε : ℝ

structure Params extends Public where
  ρ : ℝ
  J : ℝ
  B : ℝ

structure Geometry extends Params where
  P : MetricMatrix d

def Valid (p : Geometry) : Prop :=
  0 < p.R ∧ 0 < p.ε ∧ 0 < p.ρ ∧ p.P.PosSemidef ∧ 0 ≤ p.B

structure Model (p : Geometry) (f : Point p.d → ℝ) (g : Point p.d → Point p.d)
    (u : Point p.d) : Prop where
  minimum : ∀ x, f u ≤ f x
  radius : u ⬝ᵥ u ≤ p.R ^ 2
  tangent : ∀ x y, f x + g x ⬝ᵥ (y - x) ≤ f y
  smooth : ∀ x v, f (x + v) ≤ f x + g x ⬝ᵥ v +
    p.ρ * (v ⬝ᵥ v + v ⬝ᵥ (p.P *ᵥ v)) / 2
  directional : ∀ x (s : ℝ), f (x + s • u) ≤ f x + s * (g x ⬝ᵥ u) + p.B * s ^ 2 / 2

abbrev spec : Setup where
  Params := Params
  Public := Public
  Instance p := Point p.d → ℝ
  Query p := Point p.d
  Reply p := Point p.d
  Output p := Point p.d
  publicInput := Params.toPublic
  valid p := 0 < p.R ∧ 0 < p.ε ∧ 0 < p.ρ ∧ 0 ≤ p.J ∧ 0 ≤ p.B
  admissible p f oracle :=
    ∃ P : MetricMatrix p.d, ∃ g u, P.PosSemidef ∧ Real.log (1 + P).det ≤ p.J ∧
      Model ⟨p, P⟩ f g u ∧ ∀ k seed x, oracle.answer k (0, x) seed = g x
  successful p f output P :=
    ∃ u, (∀ x, f u ≤ f x) ∧ ∀ᵐ ω ∂(P : Measure _), f (output ω) - f u ≤ p.ε

end LongTails.Setups.HiddenGeometry
