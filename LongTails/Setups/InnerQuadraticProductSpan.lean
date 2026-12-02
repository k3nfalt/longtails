import LongTails.Definitions.FixedSetup
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace LongTails.Setups.InnerQuadraticProductSpan

abbrev Vec (d : ℕ) := Fin d → ℝ

def sqNorm {d : ℕ} (v : Vec d) : ℝ := ∑ i, v i ^ 2

def rhs (d : ℕ) : Vec d := fun i ↦ if i.val = 0 then 1 else 0

structure Params where
  dimension : ℕ
  accuracy : ℝ

structure Instance (d : ℕ) where
  forward : Vec d →ₗ[ℝ] Vec (d+1)
  adjoint : Vec (d+1) →ₗ[ℝ] Vec d
  residual : Vec (d+1)
  solution : Vec d

def normalProduct {d : ℕ} (I : Instance d) (v : Vec d) : Vec d :=
  I.adjoint (I.forward v)+(1/2:ℝ) • v

def modelObjective {d : ℕ} (I : Instance d) (v : Vec d) : ℝ :=
  (1/2:ℝ)*sqNorm (I.residual+I.forward v)+(1/4:ℝ)*sqNorm v

open OracleTemplate

def SpanAlgorithm (d : ℕ) (A : Algorithm (Vec d) (Vec d) (Vec d)) : Prop :=
  ∃ memory : A.State → Submodule ℝ (Vec d),
    (∀ seed, memory (A.initial seed) ≤ Submodule.span ℝ {rhs d}) ∧
    (∀ state, (A.query state).2 ∈ memory state) ∧
    (∀ state, A.output state ∈ memory state) ∧
    ∀ state reply, memory (A.update state reply) ≤ memory state ⊔ Submodule.span ℝ {reply}

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Instance p.dimension
  Query p := Vec p.dimension
  Reply p := Vec p.dimension
  Output p := Vec p.dimension
  publicInput p := p
  valid p := 0 < p.dimension ∧ 0 < p.accuracy ∧ p.accuracy < 1
  admissible p I O :=
    (∀ v w, (∑ j, I.forward v j*w j) = ∑ i, v i*I.adjoint w i) ∧
    I.adjoint I.residual = -rhs p.dimension ∧
    normalProduct I I.solution = rhs p.dimension ∧
    (∀ v, sqNorm (I.forward v) ≤ 4*sqNorm v) ∧
    ∀ k x seed, O.answer k (0, x) seed = normalProduct I x
  successful p I output P := ∀ᵐ ω ∂(P : Measure _),
    sqNorm (output ω-I.solution) ≤ p.accuracy^2*sqNorm I.solution
  allowedAlgorithm p A := SpanAlgorithm p.dimension A

abbrev fixedSpec (p : Params) : Setup := fixedSetup spec p

end LongTails.Setups.InnerQuadraticProductSpan
