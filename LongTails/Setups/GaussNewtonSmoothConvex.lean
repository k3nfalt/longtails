import LongTails.GaussNewtonOracle
import LongTails.GaussNewtonComposite

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonSmoothConvex

structure Params where
  n : ℕ
  L : ℝ
  k : ℕ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (ℝ)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (ℝ)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 2*p.k+1 ≤ p.n
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ ConvexOn ℝ univ I.F ∧
    (∃ z, ∀ x, I.F z ≤ I.F x)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _),
    ∀ z, 0 < ‖z‖ → (∀ x, I.F z ≤ I.F x) → I.F (out ω)-I.F z < 3*p.L*‖z‖^2/(32*((p.k:ℝ)+1)^2)
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonSmoothConvex
