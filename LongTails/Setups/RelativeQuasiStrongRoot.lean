import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace LongTails.Setups.RelativeQuasiStrongRoot

open OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

structure Params where
  d : ℕ
  L : ℝ
  μ : ℝ
  α : ℝ
  R : ℝ
  ε : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := (EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d)) ×
    EuclideanSpace ℝ (Fin p.d)
  Query p := EuclideanSpace ℝ (Fin p.d)
  Reply p := EuclideanSpace ℝ (Fin p.d)
  Output p := EuclideanSpace ℝ (Fin p.d)
  publicInput p := p
  valid p := 0 < p.μ ∧ 0 < p.α ∧ p.α < 1 ∧ 0 < p.ε ∧ 4 * p.ε ≤ p.R ∧
    let M := 4096 / p.α
    128 * M ^ 2 * p.μ ≤ p.L ∧ 32768 * M ^ 2 ≤ p.d
  admissible p I oracle :=
    let F := I.1
    let z := I.2
    F z = 0 ∧ ‖p.x0 - z‖ ≤ p.R ∧
    (∀ x y, ‖F x - F y‖ ≤ p.L * ‖x - y‖) ∧
    (∀ x, p.μ * ‖x - z‖ ^ 2 ≤ ⟪F x, x - z⟫) ∧
    ∃ G : EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d),
      (∀ x, ‖G x - F x‖ ≤ p.α * ‖F x‖) ∧
      ∀ history seed x, oracle.answer history (0, x) seed = G x
  successful p I output P :=
    Integrable (fun ω => ‖output ω - I.2‖) (P : Measure _) ∧
      (∫ ω, ‖output ω - I.2‖ ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.RelativeQuasiStrongRoot
