import LongTails.Setups.GaussNewtonStationaryTrap

open MeasureTheory

namespace LongTails.Setups.UndampedGaussNewtonCycle

open OracleTemplate

abbrev Instance := LongTails.Setups.GaussNewtonStationaryTrap.Instance

def UndampedAlgorithm (A : Algorithm ℝ (ℝ × ℝ) ℝ) : Prop :=
  (∀ seed, A.output (A.initial seed) = 0) ∧
  (∀ state, (A.query state).2 = A.output state) ∧
  ∀ state reply, A.output (A.update state reply) =
    A.output state - reply.2 * reply.1 / reply.2 ^ 2

abbrev spec : Setup where
  Params := ℝ
  Public := ℝ
  Instance _ := Instance
  Query _ := ℝ
  Reply _ := ℝ × ℝ
  Output _ := ℝ
  publicInput ε := ε
  valid ε := 0 < ε ∧ ε < 2
  admissible _ I O :=
    (∀ x, HasDerivAt I.residual (I.jacobian x) x) ∧
    (∀ x y, |I.jacobian x - I.jacobian y| ≤ 6 * |x - y|) ∧
    (∀ x, 3 / 4 ≤ |I.jacobian x|) ∧
    (∀ x, |I.jacobian x| ≤ 3) ∧
    (∀ x, (9 / 16 : ℝ) * |I.residual x| ^ 2 ≤ |I.jacobian x * I.residual x| ^ 2) ∧
    (∃ xstar, I.residual xstar = 0) ∧
    |I.residual 0| ≤ 2 ∧
    ∀ k x s, O.answer k (0, x) s = (I.residual x, I.jacobian x)
  successful ε I output P := ∀ᵐ ω ∂(P : Measure _), |I.residual (output ω)| ≤ ε
  allowedAlgorithm _ A := UndampedAlgorithm A

abbrev fixedSpec (ε : ℝ) : Setup := fixedSetup spec ε

end LongTails.Setups.UndampedGaussNewtonCycle
