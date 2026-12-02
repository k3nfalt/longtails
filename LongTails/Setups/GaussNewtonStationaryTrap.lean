import LongTails.Definitions.FixedSetup
import LongTails.Template
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.MetricSpace.Lipschitz

open MeasureTheory

namespace LongTails.Setups.GaussNewtonStationaryTrap

open OracleTemplate

structure Instance where
  residual : ℝ → ℝ
  jacobian : ℝ → ℝ

def NormalStepAlgorithm (A : Algorithm ℝ (ℝ × ℝ) ℝ) : Prop :=
  (∀ seed, A.output (A.initial seed) = 0) ∧
  (∀ state, (A.query state).2 = A.output state) ∧
  ∃ regularization : A.State → ℝ × ℝ → ℝ,
    (∀ state reply, 0 ≤ regularization state reply) ∧
    ∀ state reply, A.output (A.update state reply) =
      A.output state - reply.2 * reply.1 / (reply.2 ^ 2 + regularization state reply)

abbrev spec : Setup where
  Params := ℝ
  Public := ℝ
  Instance _ := Instance
  Query _ := ℝ
  Reply _ := ℝ × ℝ
  Output _ := ℝ
  publicInput ε := ε
  valid ε := 0 < ε ∧ ε < 1
  admissible _ I O :=
    (∀ x, HasDerivAt I.residual (I.jacobian x) x) ∧
    (∀ x y, |I.jacobian x - I.jacobian y| ≤ 2 * |x - y|) ∧
    (∃ xstar, I.residual xstar = 0 ∧ |I.jacobian xstar| = 2) ∧
    ∀ k x s, O.answer k (0, x) s = (I.residual x, I.jacobian x)
  successful ε I output P := ∀ᵐ ω ∂(P : Measure _), |I.residual (output ω)| ≤ ε
  allowedAlgorithm _ A := NormalStepAlgorithm A

abbrev fixedSpec (ε : ℝ) : Setup := fixedSetup spec ε

end LongTails.Setups.GaussNewtonStationaryTrap
