import LongTails.GaussNewtonOracle

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonGlobalNondegeneracy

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
  valid p := 0 < p.L ∧ 0 < p.μ ∧ 60*p.μ/p.L ≤ p.f₀ ∧ 0 < p.m ∧
    ⌊p.L*p.f₀/(51*p.μ)+5/6⌋₊ + p.m - 1 ≤ p.n ∧ 0 < p.ε ∧ p.ε < 17*p.μ/p.L
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ ‖I.F 0‖ = p.f₀ ∧ (∃ z, I.F z = 0) ∧
    (∀ x u, p.μ*‖u‖^2 ≤ ‖(I.J x).adjoint u‖^2)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), ‖I.F (out ω)‖ ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonGlobalNondegeneracy
