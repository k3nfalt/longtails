import LongTails.Template
import LongTails.Setups.StochasticGeneralizedSmoothAndConvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.SeparableLogisticLossSGD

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

noncomputable def exampleGradient {p : Params} (D : Data p) (i : Fin p.n) (w : Point p) :
    Point p :=
  -(Real.sigmoid (-⟪w, signed D i⟫) • signed D i)

noncomputable def sgd (p : Params) (η : ℝ) : Algorithm (Point p) (Point p) (Point p) where
  State := Point p
  initial := fun _ => 0
  query := fun w => (0, w)
  update := fun w g => w - η • g
  output := id

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  publicInput := id
  Instance := Instance
  Query := Point
  Reply := Point
  Output := Point
  valid p := 5 ≤ (p.n : ℕ) ∧ 3 ≤ (p.d : ℕ) ∧ 64 ≤ (p.R / p.γ) ^ 2 ∧
    0 < p.ε ∧ p.ε ≤ 1 / 16 ∧ 0 < p.γ ∧ p.γ ≤ p.R
  admissible p D O :=
    ∃ index : (k : ℕ) → O.Seed k → Fin p.n,
      (∀ k, Measurable (index k)) ∧
      LongTails.Setups.StochasticGeneralizedSmoothAndConvex.IID
        (fun k (ω : (j : ℕ) → O.Seed j) => index k (ω k))
        (PMF.uniformOfFintype (Fin p.n)).toMeasure
        (O.law : Measure ((j : ℕ) → O.Seed j)) ∧
      ∀ history q seed,
        O.answer history q seed = exampleGradient D.val (index history.length seed) q.2
  allowedAlgorithm p A := ∃ η : ℝ, 0 < η ∧ A = sgd p η
  successful p D out P := Integrable (fun ω => loss D.val (out ω)) (P : Measure _) ∧
    (∫ ω, loss D.val (out ω) ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.SeparableLogisticLossSGD
