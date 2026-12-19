import LongTails.Setups.HighDimensionalVarianceOnlySecondOrder

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.StochasticFullHessianSosp

structure Params extends HighDimensionalVarianceOnlySecondOrder.Params where
  τ : ℝ

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Jet (d : ℕ) := ℝ × Space d × (Space d →L[ℝ] Space d)

noncomputable def jet {d : ℕ} (f : Space d → ℝ) (x : Space d) : Jet d :=
  (f x, gradient f x, fderiv ℝ (gradient f) x)

noncomputable local instance (d : ℕ) : MeasurableSpace (Space d →L[ℝ] Space d) := borel _

def Model {d : ℕ} {Ω : Type} [MeasurableSpace Ω] (f : Space d → ℝ) (loss : Ω → Space d → ℝ)
    (P : Measure Ω) (σ τ : ℝ) : Prop :=
  (∀ ω, ContDiff ℝ 2 (loss ω)) ∧
  Measurable (fun z : Space d × Ω => jet (loss z.2) z.1) ∧
  (∀ x, Integrable (fun ω => jet (loss ω) x) P) ∧
  (∀ x, ∫ ω, jet (loss ω) x ∂P = jet f x) ∧
  (∀ x, Integrable (fun ω => ‖gradient (loss ω) x - gradient f x‖ ^ 2) P) ∧
  (∀ x, ∫ ω, ‖gradient (loss ω) x - gradient f x‖ ^ 2 ∂P ≤ σ ^ 2) ∧
  (∀ x, Integrable (fun ω =>
    ‖fderiv ℝ (gradient (loss ω)) x - fderiv ℝ (gradient f) x‖ ^ 2) P) ∧
  (∀ x, ∫ ω, ‖fderiv ℝ (gradient (loss ω)) x - fderiv ℝ (gradient f) x‖ ^ 2 ∂P ≤ τ ^ 2)

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Space p.d → ℝ
  Query p := Space p.d
  Reply p := Jet p.d
  Output p := Space p.d
  publicInput p := p
  valid p :=
    let γ := Real.sqrt (p.ρ * p.ε)
    let D := p.Δ * γ / p.ε ^ 2
    let b := min (p.σ / p.ε) (p.τ / γ)
    0 < p.ρ ∧ 0 < p.ε ∧ 0 < p.Δ ∧ 0 < p.δ ∧ p.δ ≤ 1 / 2 ∧
      2 ^ 130 * γ ≤ p.L ∧ 2 ^ 389 ≤ D ∧ 2 ^ 191 ≤ b ∧ D ^ 5 * b ^ 3 ≤ p.d
  admissible p f O :=
    ContDiff ℝ 2 f ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖) ∧
    (∀ x y, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ p.ρ * ‖x - y‖) ∧
    (∀ x, f 0 - f x ≤ p.Δ) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (loss : Ω → Space p.d → ℝ)
      (P : ProbabilityMeasure Ω) (S : ProbabilityMeasure (ℕ → Ω)),
      StochasticGeneralizedSmoothAndConvex.IID (fun k (ξ : ℕ → Ω) => ξ k) (P : Measure Ω) S ∧
      Model f loss P p.σ p.τ ∧
      O = { Seed := fun _ => Ω
            law := S
            answer := fun _ (_, x) ω => jet (loss ω) x }
  successful p f output P :=
    HighDimensionalVarianceOnlySecondOrder.spec.successful
      p.toParams f output P

end LongTails.Setups.StochasticFullHessianSosp
