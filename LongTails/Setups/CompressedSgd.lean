import LongTails.Template
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ProductMeasure

open MeasureTheory

namespace LongTails.Setups.CompressedSgd

open OracleTemplate

structure Params where
  E : Type u
  [normedE : NormedAddCommGroup E]
  [linearE : InnerProductSpace ℝ E]
  [completeE : CompleteSpace E]
  [measurableE : MeasurableSpace E]
  [borelE : BorelSpace E]
  [countableE : SecondCountableTopology E]
  Ω : Type
  [measurableΩ : MeasurableSpace Ω]
  L : ℝ
  R : ℝ
  σ : ℝ
  ε : ℝ
  x0 : E
  decode : E → Bool → E

attribute [instance] Params.normedE Params.linearE Params.completeE
  Params.measurableE Params.borelE Params.countableE Params.measurableΩ

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := p.E → ℝ
  Query p := p.E
  Reply _ := Bool
  Output p := p.E
  publicInput p := p
  valid q := 0 < q.L ∧ 0 ≤ q.R ∧ 0 ≤ q.σ ∧ 0 < q.ε
  admissible q f O :=
    ∃ (bits : q.E → q.Ω → Bool) (ν : ProbabilityMeasure q.Ω),
      O = { Seed := fun _ => q.Ω
            law := ⟨Measure.infinitePi (fun _ : ℕ => (ν : Measure q.Ω)), inferInstance⟩
            answer := fun _ (_, x) seed => bits x seed } ∧
      Measurable (Function.uncurry bits) ∧
      Measurable (Function.uncurry q.decode) ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ x, HasGradientAt f (gradient f x) x) ∧
      (∀ x y, ‖gradient f x - gradient f y‖ ≤ q.L * ‖x - y‖) ∧
      (∃ xstar, IsMinOn f Set.univ xstar ∧ ‖q.x0 - xstar‖ ≤ q.R) ∧
      (∀ x, ∫ ω, q.decode x (bits x ω) ∂(ν : Measure _) = gradient f x) ∧
      (∀ x, ∫ ω, ‖q.decode x (bits x ω) - gradient f x‖^2 ∂(ν : Measure _) ≤ q.σ^2) ∧
      (∀ x b, ‖q.decode x b‖ ≤ q.R)
  successful q f output P :=
    Measurable output ∧
    ∃ xstar, IsMinOn f Set.univ xstar ∧
      Integrable (fun ω => f (output ω) - f xstar) (P : Measure _) ∧
      (∫ ω, f (output ω) - f xstar ∂(P : Measure _)) ≤ q.ε

end LongTails.Setups.CompressedSgd
