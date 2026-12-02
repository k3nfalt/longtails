import LongTails.Setups.InnerQuadraticProductSpan

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace LongTails.Setups.InnerQuadraticProductSpanConditioned

open OracleTemplate
open LongTails.Setups.InnerQuadraticProductSpan (Vec Instance SpanAlgorithm sqNorm rhs)

def damping (q : ℝ) : ℝ := (1-q)^2/q

def spectralRatio (q : ℝ) : ℝ := (4+damping q)/damping q

def spectralRoot (q : ℝ) : ℝ := (1+q)/(1-q)

def qFromCondition (κ : ℝ) : ℝ := (Real.sqrt κ-1)/(Real.sqrt κ+1)

structure Params where
  dimension : ℕ
  accuracy : ℝ
  q : ℝ

def normalProduct {d : ℕ} (q : ℝ) (I : Instance d) (v : Vec d) : Vec d :=
  I.adjoint (I.forward v)+damping q • v

def modelObjective {d : ℕ} (q : ℝ) (I : Instance d) (v : Vec d) : ℝ :=
  (1/2:ℝ)*sqNorm (I.residual+I.forward v)+(damping q/2)*sqNorm v

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Instance p.dimension
  Query p := Vec p.dimension
  Reply p := Vec p.dimension
  Output p := Vec p.dimension
  publicInput p := p
  valid p := 0 < p.dimension ∧ 0 < p.accuracy ∧ p.accuracy < 1 ∧ 0 < p.q ∧ p.q < 1
  admissible p I O :=
    (∀ v w, (∑ j, I.forward v j*w j) = ∑ i, v i*I.adjoint w i) ∧
    I.adjoint I.residual = -rhs p.dimension ∧
    normalProduct p.q I I.solution = rhs p.dimension ∧
    (∀ v, sqNorm (I.forward v) ≤ 4*sqNorm v) ∧
    ∀ k x seed, O.answer k (0, x) seed = normalProduct p.q I x
  successful p I output P := ∀ᵐ ω ∂(P : Measure _),
    sqNorm (output ω-I.solution) ≤ p.accuracy^2*sqNorm I.solution
  allowedAlgorithm p A := SpanAlgorithm p.dimension A

abbrev fixedSpec (p : Params) : Setup := fixedSetup spec p

end LongTails.Setups.InnerQuadraticProductSpanConditioned
