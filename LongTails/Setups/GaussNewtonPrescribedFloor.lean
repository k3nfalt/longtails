import LongTails.GaussNewtonOracle

open MeasureTheory Set
open OracleTemplate LongTails.GaussNewtonOracle

namespace LongTails.Setups.GaussNewtonPrescribedFloor

structure Params where
  L : ℝ
  μ : ℝ
  c : ℝ
  f₀ : ℝ
  ε : ℝ

noncomputable def Params.dimension (p : Params) : ℕ :=
  ⌊p.L*Real.sqrt (p.f₀^2-p.c^2)/(51*p.μ)+5/6⌋₊

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := GaussNewtonOracle.Instance (Vec p.dimension) (Vec 2)
  Query p := Vec p.dimension
  Reply p := GaussNewtonOracle.Reply (Vec p.dimension) (Vec 2)
  Output p := Vec p.dimension
  publicInput p := p
  valid p := 0 < p.L ∧ 0 < p.μ ∧ 0 < p.c ∧ p.c < p.f₀ ∧
    60*p.μ/p.L ≤ Real.sqrt (p.f₀^2-p.c^2) ∧ 0 < p.ε ∧
    p.ε < Real.sqrt (p.c^2 + (17*p.μ/p.L)^2) - p.c
  admissible p I O := Smooth I p.L ∧ Exact I O ∧ IsLeast (range fun x ↦ ‖I.F x‖) p.c ∧
    ‖I.F 0‖ = p.f₀ ∧ (∀ x, p.μ*(‖I.F x‖^2-p.c^2) ≤ ‖(I.J x).adjoint (I.F x)‖^2)
  successful p I out P := ∀ᵐ ω ∂(P : Measure _), ‖I.F (out ω)‖ - p.c ≤ p.ε
  allowedAlgorithm _ := SpanAlgorithm

end LongTails.Setups.GaussNewtonPrescribedFloor
