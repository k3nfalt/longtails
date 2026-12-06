import LongTails.Template
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

open scoped BigOperators

noncomputable section
namespace LongTails.QuadraticProductOracle

abbrev Vec (d : ℕ) := Fin d → ℝ

def sqNorm {d : ℕ} (v : Vec d) : ℝ := ∑ i, v i ^ 2

def rhs (d : ℕ) : Vec d := fun i ↦ if i.val = 0 then 1 else 0

structure Instance (d : ℕ) where
  forward : Vec d →ₗ[ℝ] Vec (d+1)
  adjoint : Vec (d+1) →ₗ[ℝ] Vec d
  residual : Vec (d+1)
  solution : Vec d

open OracleTemplate

def SpanAlgorithm (d : ℕ) (A : Algorithm (Vec d) (Vec d) (Vec d)) : Prop :=
  ∃ memory : A.State → Submodule ℝ (Vec d),
    (∀ seed, memory (A.initial seed) ≤ Submodule.span ℝ {rhs d}) ∧
    (∀ state, (A.query state).2 ∈ memory state) ∧
    (∀ state, A.output state ∈ memory state) ∧
    ∀ state reply, memory (A.update state reply) ≤ memory state ⊔ Submodule.span ℝ {reply}

end LongTails.QuadraticProductOracle
