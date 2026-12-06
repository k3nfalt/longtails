import LongTails.GaussNewtonOracle

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonScalarFloor

structure Params where
  L : ℝ
  μg : ℝ
  c : ℝ
  Δ : ℝ
  ε : ℝ
  k : ℕ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec (p.k+p.k)) (ℝ)
  Query p := Vec (p.k+p.k)
  Reply p := GaussNewtonOracle.Reply (Vec (p.k+p.k)) (ℝ)
  Output p := Vec (p.k+p.k)
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.μg ∧ 0 < p.c ∧ 0 < p.Δ ∧ 0 < p.ε ∧
    816*p.μg ≤ p.L ∧ 0 < p.k ∧ (p.k : ℝ) ≤ p.L/(816*p.μg)*Real.log (p.Δ/(8*p.ε))
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ IsLeast (range fun x ↦ |I.F x|) p.c ∧
    |I.F 0|-p.c = p.Δ ∧ (∀ x, p.μg*p.c*(|I.F x|^2-p.c^2) ≤ ‖(I.J x).adjoint (I.F x)‖^2)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), |I.F (out ω)| - p.c ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonScalarFloor
