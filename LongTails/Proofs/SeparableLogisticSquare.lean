import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSquare

structure Params where
  n : ℕ+
  ε : ℝ
  γ : ℝ
  R : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.n)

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

def Spare {p : Params} (D : Data p) : Prop := ∃ u : Point p, ‖u‖ = 1 ∧ ∀ i, ⟪u, signed D i⟫ = 0

def Hard (p : Params) := {D : Data p // margin D = p.γ ∧ radius D = p.R ∧ Spare D}

def Hard.toInstance {p : Params} (I : Hard p) : Instance p := ⟨I.val, I.2.1, I.2.2.1⟩

noncomputable def loss {p : Params} (D : Data p) (w : Point p) : ℝ :=
  (∑ i, Real.log (1 + Real.exp (-⟪w, signed D i⟫))) / (p.n : ℝ)

noncomputable def gradient {p : Params} (D : Data p) (w : Point p) : Point p :=
  -((p.n : ℝ)⁻¹ • ∑ i, Real.sigmoid (-⟪w, signed D i⟫) • signed D i)

noncomputable def answer {p : Params} (D : Data p) (w : Point p) : Point p × Bool := by
  classical
  exact (gradient D w, decide (loss D w ≤ p.ε))

noncomputable def gd (p : Params) (η : ℝ) (w₀ : Point p) :
    Algorithm (Point p) (Point p × Bool) (Point p) where
  State := Point p
  initial := fun _ => w₀
  query := fun w => (0, w)
  update := fun w r => if r.2 then w else w - η • r.1
  output := id

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  publicInput := id
  Instance := Instance
  Query := Point
  Reply p := Point p × Bool
  Output := Point
  valid p := 5 ≤ (p.n : ℕ) ∧ 64 ≤ (p.R / p.γ)^2 ∧
    0 < p.ε ∧ p.ε < Real.log 2 ∧ 0 < p.γ ∧ p.γ ≤ p.R
  admissible _ D O :=
    ∀ history q seed, O.answer history q seed = answer D.val q.2
  allowedAlgorithm p A := ∃ η : ℝ, ∃ w₀ : Point p, 0 < η ∧ A = gd p η w₀
  successful p D out P := ∀ᵐ ω ∂(P : Measure _), loss D.val (out ω) ≤ p.ε

end LongTails.Proofs.SeparableLogisticSquare
