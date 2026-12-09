import LongTails.Setups.StronglyConvexDueling

open MeasureTheory OracleTemplate

namespace LongTails.Setups.FlatPreferenceConvex

open StronglyConvexDueling (Point Ball score)

structure Params where
  d : ℕ
  [nonzero : NeZero d]
  k : ℕ
  G : NNReal
  c : ℝ
  C : ℝ
  r : ℝ
  ε : ℝ
  δ : ℝ

attribute [instance] Params.nonzero

def signedPower (k : ℕ) (t : ℝ) : ℝ := t * |t| ^ k

structure Transfer (p : Params) (ψ : ℝ → ℝ) : Prop where
  tied : ψ 0 = 0
  bounded : ∀ t, |ψ t| ≤ 1
  increments : ∀ s ∈ Set.Icc (-p.r) p.r, ∀ t ∈ Set.Icc s p.r,
    p.c * (signedPower p.k t - signedPower p.k s) ≤ ψ t - ψ s ∧
      ψ t - ψ s ≤ p.C * (signedPower p.k t - signedPower p.k s)

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p.d → ℝ
  Query p := Ball p.d × Ball p.d
  Reply _ := Bool
  Output p := Ball p.d
  publicInput := id
  valid p := 0 < p.k ∧ 0 < p.G ∧ 0 < p.c ∧ p.c ≤ p.C ∧ 0 < p.r ∧
    p.c * p.r ^ (p.k + 1) ≤ 1 ∧ 0 < p.ε ∧ p.δ ∈ Set.Ioo 0 1
  admissible p f O := ConvexOn ℝ (Ball p.d) f ∧ LipschitzOnWith p.G f (Ball p.d) ∧
    ∃ ψ, Transfer p ψ ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : ProbabilityMeasure Ω)
      (P : ProbabilityMeasure (ℕ → Ω)) (g : (Ball p.d × Ball p.d) → Ω → Bool),
      StochasticGeneralizedSmoothAndConvex.IID (fun k (ω : ℕ → Ω) => ω k) ν P ∧
      Measurable (Function.uncurry g) ∧
      (∀ x, (∫ z, score (g x z) ∂(ν : Measure Ω)) = ψ (f x.1.val - f x.2.val)) ∧
      O = { Seed := fun _ => Ω, law := P, answer := fun _ (_, x) z => g x z }
  successful p f out P := Measurable out ∧ ∃ xstar : Ball p.d, IsMinOn f (Ball p.d) xstar.val ∧
    (P : Measure _).real {ω | p.ε < f (out ω).val - f xstar.val} ≤ p.δ

end LongTails.Setups.FlatPreferenceConvex
