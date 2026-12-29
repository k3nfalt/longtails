import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.TunedSeparatorGD

structure Params where
  n : ℕ+
  d : ℕ+
  γ : ℝ
  R : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

def Data (p : Params) := Fin p.n → Point p

noncomputable def radius {p : Params} (z : Data p) : ℝ :=
  ⨆ i, ‖z i‖

noncomputable def margin {p : Params} (z : Data p) : ℝ :=
  ⨆ u : {u : Point p // ‖u‖ = 1}, ⨅ i, ⟪u.val, z i⟫

def Instance (p : Params) := {z : Data p // margin z = p.γ ∧ radius z = p.R}

def Separates {p : Params} (z : Data p) (w : Point p) : Prop :=
  ∀ i, 0 < ⟪w, z i⟫

noncomputable def gradient {p : Params} (z : Data p) (w : Point p) : Point p :=
  -((p.n : ℝ)⁻¹ • ∑ i, Real.sigmoid (-⟪w, z i⟫) • z i)

noncomputable def answer {p : Params} (z : Data p) (w : Point p) : Point p × Bool := by
  classical
  exact (gradient z w, decide (Separates z w))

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
  valid p := 3 ≤ (p.d : ℕ) ∧ 128 ≤ (p.n : ℕ) ∧ 0 < p.γ ∧ 8*p.γ ≤ p.R
  admissible _ z O :=
    ∀ history q seed, O.answer history q seed = answer z.val q.2
  allowedAlgorithm p A := ∃ η : ℝ, ∃ w₀ : Point p, 0 < η ∧ (3 < (p.d : ℕ) ∨ w₀ = 0) ∧ A = gd p η w₀
  successful _ z out P := ∀ᵐ ω ∂(P : Measure _), Separates z.val (out ω)

end LongTails.Setups.TunedSeparatorGD
