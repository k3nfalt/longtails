import LongTails.Setups.PointwiseHessianStationarity

open MeasureTheory
open scoped RealInnerProductSpace

namespace LongTails.Setups.PointwiseHessianSosp

open OracleTemplate

structure Params where
  d : ℕ
  L₀ : ℝ
  L₁ : ℝ
  Δ : ℝ
  ε : ℝ
  δ : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)
abbrev Reply (p : Params) := ℝ × Point p × (Point p →L[ℝ] Point p)

noncomputable def defect {p : Params} (H : Point p →L[ℝ] Point p) : ℝ :=
  sSup (insert 0 {z : ℝ | ∃ v : Point p, ‖v‖ = 1 ∧ z = -⟪v, H v⟫})

def regular (p : Params) : Prop :=
  0 ≤ p.L₀ ∧ 0 ≤ p.L₁ ∧ 0 < p.L₀ + p.L₁ ∧ 0 < p.Δ ∧ 0 < p.ε ∧ 0 < p.δ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → ℝ
  Query := Point
  Reply := Reply
  Output := Point
  publicInput := id
  valid p :=
    let B := p.L₀ + Real.sqrt p.L₁ * p.δ
    let S := p.Δ * max (Real.sqrt (p.L₀ + p.L₁ * p.ε) / (p.ε * Real.sqrt p.ε)) (B ^ 2 / p.δ ^ 3)
    regular p ∧ 2 ^ 400 * (1 + ⌈S + p.ε * B / p.δ ^ 2⌉₊) ^ 4 ≤ p.d
  admissible p f O :=
    ContDiff ℝ 3 f ∧
    (∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.L₀ + p.L₁ * ‖gradient f x‖) ∧
    (∀ x, f 0 - f x ≤ p.Δ) ∧
    (∀ history seed x, O.answer history (0, x) seed =
      (f x, gradient f x, fderiv ℝ (gradient f) x))
  successful p f output P :=
    Measurable output ∧
    Integrable (fun ω => ‖gradient f (output ω)‖) (P : Measure _) ∧
    (∫ ω, ‖gradient f (output ω)‖ ∂(P : Measure _)) ≤ p.ε ∧
    Integrable (fun ω => defect (p := p) (fderiv ℝ (gradient f) (output ω))) (P : Measure _) ∧
    (∫ ω, defect (p := p) (fderiv ℝ (gradient f) (output ω)) ∂(P : Measure _)) ≤ p.δ

end LongTails.Setups.PointwiseHessianSosp
