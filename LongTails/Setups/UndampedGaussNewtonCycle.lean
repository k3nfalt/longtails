import LongTails.Template
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory

namespace LongTails.Setups.UndampedGaussNewtonCycle

open OracleTemplate

structure Instance where
  residual : ℝ → ℝ
  jacobian : ℝ → ℝ

structure Params where
  ε : ℝ
  K : ℕ

def UndampedAlgorithm (A : Algorithm ℝ (ℝ × ℝ) ℝ) : Prop :=
  (∀ seed, A.output (A.initial seed) = 0) ∧
  (∀ state, (A.query state).2 = A.output state) ∧
  ∀ state reply, A.output (A.update state reply) =
    A.output state - reply.2 * reply.1 / reply.2 ^ 2

abbrev spec : Setup where
  Params := Params
  Public := ℝ
  Instance _ := Instance
  Query _ := ℝ
  Reply _ := ℝ × ℝ
  Output _ := ℝ
  publicInput p := p.ε
  valid p := 0 < p.ε ∧ p.ε < 2
  admissible _ I O :=
    (∀ x, HasDerivAt I.residual (I.jacobian x) x) ∧
    (∀ x y, |I.jacobian x - I.jacobian y| ≤ 6 * |x - y|) ∧
    (∀ x, 3 / 4 ≤ |I.jacobian x|) ∧
    (∀ x, |I.jacobian x| ≤ 3) ∧
    (∀ x, (9 / 16 : ℝ) * |I.residual x| ^ 2 ≤ |I.jacobian x * I.residual x| ^ 2) ∧
    (∃ xstar, I.residual xstar = 0) ∧
    |I.residual 0| ≤ 2 ∧
    ∀ k x s, O.answer k (0, x) s = (I.residual x, I.jacobian x)
  successful p I output P := ∀ᵐ ω ∂(P : Measure _), |I.residual (output ω)| ≤ p.ε
  allowedAlgorithm _ A := UndampedAlgorithm A

end LongTails.Setups.UndampedGaussNewtonCycle
