import LongTails.TemplatePrivate
import Mathlib.Analysis.Calculus.Deriv.Pow

open MeasureTheory

namespace LongTails.Setups.PrivateStochasticConvex

open OracleTemplate

structure Params where
  n : ℕ
  G : ℝ
  ε : ℝ
  εdp : ℝ
  δ : ℝ

noncomputable def mean (p : Params) (I : Fin p.n → ℝ) : ℝ := (1 / (p.n : ℝ)) * ∑ i, I i

noncomputable def risk (p : Params) (I : Fin p.n → ℝ) (x : ℝ) : ℝ := (x - mean p I) ^ 2 / 2

noncomputable def scale (p : Params) : ℝ := 2 * p.G / ((p.n : ℝ) * p.εdp)

noncomputable def exactLaw : ProbabilityMeasure ((k : ℕ) → Unit) :=
  ⟨Measure.dirac (fun _ => ()), inferInstance⟩

noncomputable def exactOracle (g : ℝ → ℝ) : Oracle ℝ ℝ 1 where
  Seed := fun _ => Unit
  law := exactLaw
  answer := fun _ q _ => g q.2

abbrev spec : PrivateSetup where
  Params := Params
  Public := Params
  Instance p := Fin p.n → ℝ
  Query _ := ℝ
  Reply _ := ℝ
  Output _ := ℝ
  outputMeasurable _ := inferInstance
  publicInput p := p
  neighbouring _ I I' := ∃ i, ∀ j, j ≠ i → I j = I' j
  valid q := 0 < q.n ∧ 0 < q.G ∧ 0 < q.εdp ∧ 0 < q.ε ∧ 0 ≤ q.δ ∧
    4 * q.G ^ 2 / ((q.n : ℝ) ^ 2 * q.εdp ^ 2) ≤ q.ε
  admissible q I O :=
    (∀ i, |I i| ≤ q.G) ∧
    ∃ g : ℝ → ℝ, (∀ x, HasDerivAt (risk q I) (g x) x) ∧ O = exactOracle g
  privateLaw q _ _ := DP q.εdp q.δ
  successful q I output P :=
    Measurable output ∧
    ∃ xstar, IsMinOn (risk q I) Set.univ xstar ∧
      Integrable (fun ω => risk q I (output ω) - risk q I xstar) (P : Measure _) ∧
      (∫ ω, risk q I (output ω) - risk q I xstar ∂(P : Measure _)) ≤ q.ε

end LongTails.Setups.PrivateStochasticConvex
