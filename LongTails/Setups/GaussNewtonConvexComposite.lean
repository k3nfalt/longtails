import LongTails.GaussNewtonOracle
import LongTails.GaussNewtonComposite

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonConvexComposite

structure Params where
  n : ℕ
  m : ℕ
  L : ℝ
  h : Vec m → ℝ
  s : ℝ
  ε : ℝ
  R : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (Vec p.m)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (Vec p.m)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.ε ∧ 0 ≤ p.R
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ Minorizing p.h I ∧
    IsLeast (range (p.h ∘ I.F)) p.s ∧
    Metric.infDist 0 {z | p.h (I.F z) = p.s} ≤ p.R
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), p.h (I.F (out ω))-p.s ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonConvexComposite
