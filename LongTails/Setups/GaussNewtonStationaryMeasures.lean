import LongTails.GaussNewtonOracle
import Mathlib.Analysis.Calculus.Gradient.Basic

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonStationaryMeasures

structure Params where
  n : ℕ
  m : ℕ
  L : ℝ
  Δ : ℝ
  c : ℝ
  ε : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.n) (Vec p.m)
  Query p := Vec p.n
  Reply p := GaussNewtonOracle.Reply (Vec p.n) (Vec p.m)
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.ε ∧ 408*p.ε^2/p.L ≤ p.Δ ∧ 0 ≤ p.c ∧ 0 < p.m ∧
    ⌊p.L*p.Δ/(816*p.ε^2)+1/2⌋₊ ≤ p.n
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ IsLeast (range fun x ↦ ‖I.F x‖) p.c ∧
    ‖I.F 0‖-p.c ≤ p.Δ
  successful p I out P := ∀ᵐ ω ∂(P : Measure _),
    ‖gradient (fun y ↦ ‖I.F y‖) (out ω)‖ ≤ p.ε ∨
    ∃ three v, IsMinOn (localModel three (I.F (out ω)) (I.J (out ω)) p.L) univ v ∧
      p.L*‖v‖ ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonStationaryMeasures
