import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open scoped RealInnerProductSpace
open OracleTemplate MeasureTheory

namespace LongTails.Setups.RelativeQuasiStrongMonotone

structure Params where
  d : ℕ
  x0 : EuclideanSpace ℝ (Fin d)
  μ : ℝ
  L : ℝ
  α : ℝ
  R : ℝ
  ε : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := (EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d)) ×
    EuclideanSpace ℝ (Fin p.d)
  Query p := EuclideanSpace ℝ (Fin p.d)
  Reply p := EuclideanSpace ℝ (Fin p.d)
  Output p := EuclideanSpace ℝ (Fin p.d)
  publicInput := fun p => p
  valid p := 0 < p.μ ∧ 0 < p.α ∧ p.α < 1 ∧ 2048 * p.μ ≤ p.α ^ 2 * p.L ∧
    0 < p.ε ∧ 4 * p.ε ≤ p.R ∧ 262144 ≤ p.d * p.α ^ 2
  admissible p I oracle :=
    let F := I.1
    let z := I.2
    F z = 0 ∧ ‖p.x0 - z‖ ≤ p.R ∧
    (∀ x y, ‖F x - F y‖ ≤ p.L * ‖x - y‖) ∧
    (∀ x, p.μ * ‖x - z‖ ^ 2 ≤ ⟪F x, x - z⟫) ∧
    ∃ G : EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d),
      (∀ x, ‖G x - F x‖ ≤ p.α * ‖F x‖) ∧
      ∀ history x seed, oracle.answer history (0, x) seed = G x
  successful p I output P :=
    Integrable (fun ω => ‖output ω - I.2‖ ^ 2) (P : Measure _) ∧
    (∫ ω, ‖output ω - I.2‖ ^ 2 ∂(P : Measure _)) ≤ p.ε ^ 2

end LongTails.Setups.RelativeQuasiStrongMonotone
