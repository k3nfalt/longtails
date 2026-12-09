import LongTails.GaussNewtonOracle

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonResidualFloor

structure Params where
  n : ℕ
  m : ℕ
  L : ℝ
  μ : ℝ
  f₀ : ℝ
  ε : ℝ
  c : ℝ
  three : Bool

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (Vec p.m)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (Vec p.m)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.μ ∧ 0 < p.ε ∧ 0 < p.c
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ ‖I.F 0‖ ≤ p.f₀ ∧
    (∀ y, p.c ≤ ‖I.F y‖) ∧ (∀ y, ‖I.F y‖ ≤ ‖I.F 0‖ →
      p.μ*(‖I.F y‖^2-p.c^2) ≤ ‖(I.J y).adjoint (I.F y)‖^2)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), ‖I.F (out ω)‖-p.c ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonResidualFloor
