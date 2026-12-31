import LongTails.Setups.StronglyConvexDueling
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open MeasureTheory OracleTemplate

namespace LongTails.Setups.PowerMarginConvex

open StronglyConvexDueling (Point Ball score)

structure Params where
  d : ℕ
  [nonzero : NeZero d]
  G : NNReal
  β : ℝ
  κ : ℝ
  K : ℝ
  ρ : ℝ
  z₀ : ℝ
  ε : ℝ

attribute [instance] Params.nonzero

structure Transfer (p : Params) (ψ : ℝ → ℝ) : Prop where
  bounded : ∀ t, |ψ t| ≤ 1
  margin : ∀ t ∈ Set.Ioc 0 p.ρ, p.κ * t ^ p.β ≤ (ψ t - ψ (-t)) / 2
  angle : ∀ t, |t| ≤ p.z₀ → |Real.arcsin (ψ t) - Real.arcsin (ψ 0)| ≤ p.K * |t| ^ p.β

def parameterRange (p : Params) : Prop :=
  0 < p.G ∧ p.β ∈ Set.Ioo 0 2 ∧ 0 < p.κ ∧ 0 < p.K ∧
    p.ρ ∈ Set.Ioc 0 1 ∧ p.z₀ ∈ Set.Ioc 0 2 ∧ 0 < p.ε

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p.d → ℝ
  Query p := Ball p.d × Ball p.d
  Reply _ := Bool
  Output p := Ball p.d
  publicInput := id
  valid p := parameterRange p ∧ ∃ ψ, Transfer p ψ
  admissible p f O := ConvexOn ℝ (Ball p.d) f ∧ LipschitzOnWith p.G f (Ball p.d) ∧
    ∃ ψ, Transfer p ψ ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ProbabilityMeasure Ω)
      (P : ProbabilityMeasure (ℕ → Ω)) (g : (Ball p.d × Ball p.d) → Ω → Bool),
      StochasticGeneralizedSmoothAndConvex.IID (fun k (ω : ℕ → Ω) => ω k) ν P ∧
      Measurable (Function.uncurry g) ∧
      (∀ x, (∫ z, score (g x z) ∂(ν : Measure Ω)) = ψ (f x.1.val - f x.2.val)) ∧
      O = { Seed := fun _ => Ω, law := P, answer := fun _ (_, x) z => g x z }
  successful p f out P := Measurable out ∧ ∃ xstar : Ball p.d, IsMinOn f (Ball p.d) xstar.val ∧
    Integrable (fun ω => f (out ω).val - f xstar.val) (P : Measure _) ∧
    (∫ ω, f (out ω).val - f xstar.val ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.PowerMarginConvex
