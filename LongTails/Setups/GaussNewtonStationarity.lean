import LongTails.GaussNewtonOracle

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonStationarity

structure Params where
  n : ℕ
  m : ℕ
  L : ℝ
  Δ : ℝ
  c : ℝ
  ε : ℝ
  three : Bool

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (Vec p.m)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (Vec p.m)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.ε
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ ‖I.F 0‖-p.c ≤ p.Δ ∧
    (∀ y, p.c ≤ ‖I.F y‖)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), ∃ v,
    IsMinOn (localModel p.three (I.F (out ω)) (I.J (out ω)) p.L) univ v ∧ p.L*‖v‖ ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonStationarity
