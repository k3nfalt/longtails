import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.SeparableLogisticStepPolicy

structure Params where
  n : ℕ+
  d : ℕ+
  ε : ℝ
  γ : ℝ
  R : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

structure Data (p : Params) where
  x : Fin p.n → Point p
  positive : Fin p.n → Bool

noncomputable def signed {p : Params} (D : Data p) (i : Fin p.n) : Point p :=
  if D.positive i then D.x i else -D.x i

noncomputable def radius {p : Params} (D : Data p) : ℝ :=
  ⨆ i, ‖D.x i‖

noncomputable def margin {p : Params} (D : Data p) : ℝ :=
  ⨆ u : {u : Point p // ‖u‖ = 1}, ⨅ i, ⟪u.val, signed D i⟫

def Instance (p : Params) := {D : Data p // margin D = p.γ ∧ radius D = p.R}

noncomputable def loss {p : Params} (D : Data p) (w : Point p) : ℝ :=
  (∑ i, Real.log (1 + Real.exp (-⟪w, signed D i⟫))) / (p.n : ℝ)

noncomputable def gradient {p : Params} (D : Data p) (w : Point p) : Point p :=
  -((p.n : ℝ)⁻¹ • ∑ i, Real.sigmoid (-⟪w, signed D i⟫) • signed D i)

noncomputable def answer {p : Params} (D : Data p) (w : Point p) : Point p × ℝ :=
  (gradient D w, loss D w)

abbrev Policy (p : Params) := List (Point p × ℝ) → ℝ

noncomputable def gd (p : Params) (η : Policy p) :
    Algorithm (Point p) (Point p × ℝ) (Point p) where
  State := Point p × List (Point p × ℝ)
  initial := fun _ => (0, [])
  query := fun s => (0, s.1)
  update := fun s r => by
    classical
    exact if r.2 ≤ p.ε then s else (s.1 - η (s.2 ++ [r]) • r.1, s.2 ++ [r])
  output := fun s => s.1

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  publicInput := id
  Instance := Instance
  Query := Point
  Reply p := Point p × ℝ
  Output := Point
  valid p := 0 < p.γ ∧ p.γ ≤ p.R ∧ 0 < p.ε ∧ p.ε < Real.log 2
  admissible _ D O :=
    ∀ history q seed, O.answer history q seed = answer D.val q.2
  allowedAlgorithm p A := ∃ η : Policy p, A = gd p η
  successful p D out P := ∀ᵐ ω ∂(P : Measure _), loss D.val (out ω) ≤ p.ε

end LongTails.Setups.SeparableLogisticStepPolicy
