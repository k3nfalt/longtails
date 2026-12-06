import LongTails.QuadraticProductOracle

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace LongTails.Setups.InnerQuadraticProductSpan

open LongTails.QuadraticProductOracle

structure Params where
  dimension : ℕ
  accuracy : ℝ

def normalProduct {d : ℕ} (I : Instance d) (v : Vec d) : Vec d :=
  I.adjoint (I.forward v)+(1/2:ℝ) • v

def modelObjective {d : ℕ} (I : Instance d) (v : Vec d) : ℝ :=
  (1/2:ℝ)*sqNorm (I.residual+I.forward v)+(1/4:ℝ)*sqNorm v

open OracleTemplate

def Valid (p : Params) : Prop := 0 < p.dimension ∧ 0 < p.accuracy ∧ p.accuracy < 1

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Instance p.dimension
  Query p := Vec p.dimension
  Reply p := Vec p.dimension
  Output p := Vec p.dimension
  publicInput p := p
  valid p := Valid p ∧ 2 ≤ p.dimension ∧ p.accuracy < 3 / 16
  admissible p I O :=
    (∀ v w, (∑ j, I.forward v j*w j) = ∑ i, v i*I.adjoint w i) ∧
    I.adjoint I.residual = -rhs p.dimension ∧
    normalProduct I I.solution = rhs p.dimension ∧
    (∀ v, sqNorm (I.forward v) ≤ 4*sqNorm v) ∧
    ∀ k x seed, O.answer k (0, x) seed = normalProduct I x
  successful p I output P := ∀ᵐ ω ∂(P : Measure _),
    sqNorm (output ω-I.solution) ≤ p.accuracy^2*sqNorm I.solution
  allowedAlgorithm p A := SpanAlgorithm p.dimension A

end LongTails.Setups.InnerQuadraticProductSpan
