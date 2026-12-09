import LongTails.GaussNewtonOracle

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonNondegenerate

structure Params where
  n : ℕ
  m : ℕ
  L : ℝ
  μ : ℝ
  f₀ : ℝ
  ε : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (Vec p.m)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (Vec p.m)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.μ ∧ 0 < p.ε ∧ p.L/p.μ*p.ε ≤ 1/2
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ ‖I.F 0‖ ≤ p.f₀ ∧
    (∀ y, ‖I.F y‖ ≤ ‖I.F 0‖ → ∀ u, Real.sqrt p.μ*‖u‖ ≤ ‖(I.J y).adjoint u‖)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), ‖I.F (out ω)‖ ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonNondegenerate
