import LongTails.Setups.SharpLipschitzConvex
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.RelativeSharp

structure Params extends SharpLipschitzConvex.Params where
  α : ℝ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := EuclideanSpace ℝ (Fin p.d) → ℝ
  Query p := EuclideanSpace ℝ (Fin p.d)
  Reply p := EuclideanSpace ℝ (Fin p.d)
  Output p := EuclideanSpace ℝ (Fin p.d)
  publicInput p := p
  valid p := 0 < p.μ ∧ p.μ ≤ p.L ∧ 0 < p.D ∧ 0 < p.ε ∧ 0 ≤ p.α ∧ p.α < p.μ / p.L
  admissible p f O :=
    ConvexOn ℝ Set.univ f ∧
    (∀ x y, |f x - f y| ≤ p.L * ‖x - y‖) ∧
    (∃ z, IsMinOn f Set.univ z ∧ ‖p.x0 - z‖ ≤ p.D) ∧
    (∀ x, ∃ z, IsMinOn f Set.univ z ∧ p.μ * ‖x - z‖ ≤ f x - f z) ∧
    ∃ G : EuclideanSpace ℝ (Fin p.d) → EuclideanSpace ℝ (Fin p.d),
      (∀ x, ∃ g, (∀ y, f x + ⟪g, y - x⟫ ≤ f y) ∧ ‖G x - g‖ ≤ p.α * ‖g‖) ∧
      ∀ h x s, O.answer h (0, x) s = G x
  successful p f output P :=
    let X := {z | IsMinOn f Set.univ z}
    Integrable (fun ω => Metric.infDist (output ω) X) (P : Measure _) ∧
    (∫ ω, Metric.infDist (output ω) X ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.RelativeSharp
