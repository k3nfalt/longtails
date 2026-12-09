import LongTails.GaussNewtonOracle
import LongTails.GaussNewtonComposite

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonSharpComposite

structure Params where
  n : ℕ
  m : ℕ
  L : ℝ
  h : Vec m → ℝ
  s : ℝ
  ε : ℝ
  γ : ℝ
  Δ : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (Vec p.m)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (Vec p.m)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.γ ∧ 0 < p.ε ∧ p.ε ≤ p.γ^2/(2*p.L)
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ Minorizing p.h I ∧
    IsLeast (range (p.h ∘ I.F)) p.s ∧
    p.h (I.F 0)-p.s ≤ p.Δ ∧ (∀ v, p.h (I.F v) ≤ p.h (I.F 0) →
      p.γ*Metric.infDist v {z | p.h (I.F z) = p.s} ≤ p.h (I.F v)-p.s)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), p.h (I.F (out ω))-p.s ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonSharpComposite
