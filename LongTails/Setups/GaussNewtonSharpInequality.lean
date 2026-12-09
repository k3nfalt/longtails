import LongTails.GaussNewtonOracle
import LongTails.GaussNewtonComposite

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonSharpInequality

structure Params where
  n : ℕ
  L : ℝ
  γ : ℝ
  Δ : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (ℝ)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (ℝ)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.γ ∧ 0 < p.Δ ∧ 6*p.γ^2 ≤ p.L*p.Δ ∧
    ⌊Real.sqrt (p.L*p.Δ/(6*p.γ^2))⌋₊+1 ≤ p.n
  admissible p I O := Smooth I p.L ∧ Exact I O ∧
    (∀ x y, I.F x + I.J x (y-x) ≤ I.F y) ∧ (∃ z, max (I.F z) 0 = 0) ∧
    max (I.F 0) 0 = p.Δ ∧
    (∀ x, p.γ*Metric.infDist x {z | max (I.F z) 0 = 0} ≤ max (I.F x) 0)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), max (I.F (out ω)) 0 ≤ p.Δ/7
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonSharpInequality
