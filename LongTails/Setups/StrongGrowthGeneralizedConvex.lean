import LongTails.Setups.GapSmoothStrongGrowth
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory

namespace LongTails.Setups.StrongGrowthGeneralizedConvex

open OracleTemplate

structure Params where
  d : ℕ
  Ω : Type
  [measurableΩ : MeasurableSpace Ω]
  L0 : ℝ
  L1 : ℝ
  R : ℝ
  ρ : ℝ
  ε : ℝ
  δ : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

attribute [instance] Params.measurableΩ

abbrev Space (p : Params) := EuclideanSpace ℝ (Fin p.d)

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Space p → ℝ
  Query p := Space p
  Reply p := Space p
  Output p := Space p
  publicInput p := p
  valid p := 0 < p.L0 ∧ 0 ≤ p.L1 ∧ 0 < p.R ∧ 1 ≤ p.ρ ∧ 0 < p.ε ∧ 0 < p.δ ∧ p.δ < 1
  admissible p f O :=
    ∃ (g : Space p → p.Ω → Space p) (μ : ProbabilityMeasure p.Ω)
      (P : ProbabilityMeasure (ℕ → p.Ω)),
    StochasticGeneralizedSmoothAndConvex.IID (fun k (ξ : ℕ → p.Ω) => ξ k)
      (μ : Measure _) (P : Measure _) ∧
    O = { Seed := fun _ => p.Ω
          law := P
          answer := fun _ (_, x) seed => g x seed } ∧
    ConvexOn ℝ Set.univ f ∧
    (∀ x, HasGradientAt f (gradient f x) x) ∧ Continuous (gradient f) ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤
      (p.L0 + p.L1 * sSup ((fun z => ‖gradient f z‖) '' segment ℝ x y)) * ‖x - y‖) ∧
    (∃ u, IsMinOn f Set.univ u ∧ ‖p.x0 - u‖ ≤ p.R) ∧
    GapSmoothStrongGrowth.IsStrongGrowthOracle (μ : Measure _) f g p.ρ
  successful p f output P :=
    Measurable output ∧ ∃ u, IsMinOn f Set.univ u ∧
      (P : Measure _) {ω | p.ε < f (output ω) - f u} ≤ ENNReal.ofReal p.δ

end LongTails.Setups.StrongGrowthGeneralizedConvex
