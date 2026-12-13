import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace Real

namespace LongTails.Setups.ParallelRelativeMonotone

structure Params where
  d : ℕ
  m : ℕ
  P : ℕ
  L : ℝ
  R : ℝ
  ε : ℝ
  α : ℝ
  p : ℝ

abbrev Space (q : Params) := PiLp 2 (fun _ : Fin (2 * q.d) => EuclideanSpace ℝ (Fin q.m))

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  Instance q := Space q → Space q
  Query q := Fin q.P → Space q
  Reply q := Fin q.P → Space q
  Output q := Space q
  publicInput q := q
  valid q :=
    let θ := q.p * π / 2
    0 < q.P ∧ 0 < q.L ∧ 0 < q.R ∧ 0 < q.ε ∧ 0 < q.p ∧ q.p ≤ 1 ∧
    Real.cos θ < q.α ∧ q.α < 1 ∧ 80 * q.ε ≤ q.L * q.R * q.p ∧
    ⌈(q.L * q.R * q.p / (40 * q.ε)) ^ (1 / q.p)⌉₊ + 4 ≤ 2 * q.d ∧
    1024 * Real.log (32 * (q.d : ℝ) ^ 2 * (q.P : ℝ)) ≤ q.m * (q.α ^ 2 - Real.cos θ ^ 2)
  admissible q F O :=
    (∀ x y, 0 ≤ ⟪F x - F y, x - y⟫) ∧
    (∀ x y, ‖F x - F y‖ ≤ q.L * ‖x - y‖) ∧
    (∃ xstar, F xstar = 0 ∧ ‖xstar‖ ≤ q.R) ∧
    ∃ G : Space q → Space q,
      (∀ x, ‖G x - F x‖ ≤ q.α * ‖F x‖) ∧
      (∀ x y, ‖G x - G y‖ ≤ 10 * q.L * ‖x - y‖) ∧
      ∀ h i x seed, O.answer h (i, x) seed = fun j => G (x j)
  successful q F output P :=
    Integrable (fun ω => ‖F (output ω)‖) (P : Measure _) ∧
    (∫ ω, ‖F (output ω)‖ ∂(P : Measure _)) ≤ q.ε

end LongTails.Setups.ParallelRelativeMonotone
