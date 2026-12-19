import LongTails.Setups.SmoothAndConvex
import LongTails.Setups.StochasticGeneralizedSmoothAndConvex

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.IntermittentPairedGradients

open StochasticGeneralizedSmoothAndConvex (IID)

structure Params extends SmoothAndConvex.Public where
  [measurableE : MeasurableSpace E]
  [borelE : BorelSpace E]
  [countableE : SecondCountableTopology E]
  Ω : Type
  [measurableΩ : MeasurableSpace Ω]
  D : ℝ
  V : ℝ
  σ : ℝ
  m : ℕ
  K : ℕ
  ε : ℝ

attribute [instance] Params.measurableE Params.borelE Params.countableE Params.measurableΩ

inductive Program (E : Type*)
  | done (out : E × E)
  | pair (x z : E) (next : E → E → Program E)

def run {E Ω : Type*} [Zero E] (g : E → Ω → E) :
    ℕ → Program E → (ℕ → Ω) → E × E
  | _, .done out, _ => out
  | 0, .pair _ _ _, _ => (0, 0)
  | k+1, .pair x z next, ξ =>
    run g k (next (g x (ξ 0)) (g z (ξ 0))) (fun i => ξ (i+1))

inductive Query (p : Params)
  | batch (x : p.E)
  | localWork (plans : Fin p.m → Program p.E)

noncomputable def answer (p : Params) (g : p.E → p.Ω → p.E)
    (q : Query p) (ξ : ℕ → p.Ω) (j : ℕ) : p.E × p.E :=
  match q with
  | .batch x =>
    (((p.m * p.K : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (p.m * p.K), g x (ξ i), 0)
  | .localWork plans =>
    if h : j < p.m then run g p.K (plans ⟨j, h⟩) (fun k => ξ (j * p.K + k))
    else (0, 0)

noncomputable def oracle (p : Params) (g : p.E → p.Ω → p.E)
    (P : ProbabilityMeasure (ℕ → ℕ → p.Ω)) :
    Oracle (Query p) (ℕ → p.E × p.E) where
  Seed := fun _ => ℕ → p.Ω
  law := P
  answer := fun _ q => answer p g q.2

structure Model (p : Params) (f : p.E → ℝ) (g : p.E → p.Ω → p.E)
    (μ : Measure p.Ω) (r : p.E) : Prop where
  convex : ConvexOn ℝ Set.univ f
  grad : ∀ x, HasGradientAt f (gradient f x) x
  smooth : ∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖
  minimum : IsMinOn f Set.univ r
  radius : ‖p.x0 - r‖ ≤ p.D
  measurable : Measurable (Function.uncurry g)
  integrable : ∀ x, Integrable (g x) μ
  unbiased : ∀ x, (∫ ω, g x ω ∂μ) = gradient f x
  second : ∀ x, Integrable (fun ω => ‖g x ω - gradient f x‖^2) μ
  noise : (∫ ω, ‖g r ω - gradient f r‖^2 ∂μ) ≤ p.σ^2
  variation : ∀ z x, (∫ ω, ‖(g x ω - gradient f x) - (g z ω - gradient f z)‖^2 ∂μ) ≤
    2 * p.V * (f z - f x - ⟪gradient f x, z - x⟫)

structure Valid (p : Params) : Prop where
  smooth : 0 < p.L
  radius : 0 < p.D
  variation : 0 ≤ p.V
  noise : 0 ≤ p.σ
  workers : 0 < p.m
  steps : 0 < p.K
  accuracy : 0 < p.ε

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := p.E → ℝ
  Query := Query
  Reply p := ℕ → p.E × p.E
  Output p := p.E
  publicInput := id
  valid := Valid
  admissible p f O :=
    ∃ (g : p.E → p.Ω → p.E) (μ : ProbabilityMeasure p.Ω)
      (ν : ProbabilityMeasure (ℕ → p.Ω)) (P : ProbabilityMeasure (ℕ → ℕ → p.Ω)) (r : p.E),
      IID (fun k (ξ : ℕ → p.Ω) => ξ k) (μ : Measure _) (ν : Measure (ℕ → p.Ω)) ∧
      IID (fun k (ξ : ℕ → ℕ → p.Ω) => ξ k) (ν : Measure _) (P : Measure (ℕ → ℕ → p.Ω)) ∧
      Model p f g (μ : Measure _) r ∧ O = oracle p g P
  successful p f output P :=
    Measurable output ∧ ∃ r, IsMinOn f Set.univ r ∧
      Integrable (fun ω => f (output ω) - f r) (P : Measure _) ∧
      (∫ ω, f (output ω) - f r ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.IntermittentPairedGradients
