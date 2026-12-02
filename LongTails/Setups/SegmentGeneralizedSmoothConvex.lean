import LongTails.Setups.RadiusOnlyGeneralizedSmoothConvex

namespace LongTails.Setups.SegmentGeneralizedSmoothConvex

open OracleTemplate
open RadiusOnlyGeneralizedSmoothConvex (Public Params)

def Regular {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (L0 L1 : ℝ) (f : E → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ (∀ x, HasGradientAt f (gradient f x) x) ∧
    Continuous (gradient f) ∧ ∀ x y, ‖gradient f x - gradient f y‖ ≤
      (L0 + L1 * sSup ((fun z => ‖gradient f z‖) '' segment ℝ x y)) * ‖x - y‖

abbrev spec : Setup where
  Params := Params
  Public := Public
  Instance p := p.E → ℝ
  Query p := p.E
  Reply p := p.E
  Output p := p.E
  publicInput := Params.toPublic
  valid p := 0 < p.L0 ∧ 0 ≤ p.L1 ∧ 0 < p.R ∧ 0 < p.ε
  admissible p f O := Regular p.L0 p.L1 f ∧
    (∀ h seed x, O.answer h (0, x) seed = gradient f x) ∧
    ∃ u, IsMinOn f Set.univ u ∧ ‖p.x0 - u‖ ≤ p.R
  successful p f out P := ∃ u, IsMinOn f Set.univ u ∧
    ∀ᵐ ω ∂(P : MeasureTheory.Measure _), f (out ω) - f u ≤ p.ε

end LongTails.Setups.SegmentGeneralizedSmoothConvex
