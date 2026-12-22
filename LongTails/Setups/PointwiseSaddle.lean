import LongTails.Setups.PointwiseHessianStationarity

namespace LongTails.Setups.PointwiseSaddle

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

structure Params where
  d : ℕ
  L₀ : ℝ
  L₁ : ℝ
  Δ : ℝ
  ε : ℝ
  δ : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)
abbrev Reply (p : Params) := ℝ × Point p × (Point p →L[ℝ] Point p)

def positive (p : Params) : Prop :=
  0 ≤ p.L₀ ∧ 0 ≤ p.L₁ ∧ 0 < p.L₀ + p.L₁ ∧ 0 < p.Δ ∧ 0 < p.ε ∧ 0 < p.δ

def dimension (p : Params) : Prop :=
  let M := p.L₀ / p.δ + Real.sqrt p.L₁
  let S := p.Δ * Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)
  let C := p.Δ * M ^ 2 / p.δ
  2 ^ 252 * (1 + S + C + p.ε * M / p.δ) ^ 4 ≤ (p.d : ℝ)

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → ℝ
  Query := Point
  Reply := Reply
  Output := Point
  publicInput p := p
  valid p := positive p ∧ dimension p
  admissible p f O :=
    ContDiff ℝ 3 f ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖) ∧
    (∀ x, f 0 - f x ≤ p.Δ) ∧
    (∀ history seed x, O.answer history (0, x) seed =
      (f x, gradient f x, fderiv ℝ (gradient f) x))
  successful p f output P :=
    Measurable output ∧ Integrable (fun ω => ‖gradient f (output ω)‖) (P : Measure _) ∧
    (∫ ω, ‖gradient f (output ω)‖ ∂(P : Measure _)) ≤ p.ε ∧
    ∃ κ, Integrable κ (P : Measure _) ∧ (∫ ω, κ ω ∂(P : Measure _)) ≤ p.δ ∧
      ∀ ω, 0 ≤ κ ω ∧ ∀ v, -κ ω * ‖v‖ ^ 2 ≤ ⟪v, fderiv ℝ (gradient f) (output ω) v⟫

end LongTails.Setups.PointwiseSaddle
