import LongTails.TemplateOnline
import LongTails.Setups.StochasticSmoothAndConvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Data.PNat.Defs

open MeasureTheory

namespace LongTails.Setups.AsyncScheduleAdvice

open OracleTemplate
open LongTails.Setups.StochasticSmoothAndConvex (IsStochasticGradient)

/-- Public problem data. The center need not be the first query. -/
structure Data where
  d : ℕ+
  L : ℝ
  R : ℝ
  σ : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

abbrev Point (q : Data) := EuclideanSpace ℝ (Fin q.d)
abbrev Reply (q : Data) := ℕ × Point q
abbrev Method (q : Data) := Algorithm (Point q) (Reply q) (Point q)

/-- Round t returns a fresh gradient at query t - delay(t). Only the replies reveal delays. -/
structure Params where
  data : Data
  delay : (t : ℕ) → Fin (t + 1)

variable {q : Data}

/-- Decisions must be measurable in the private seed and the history of replies. -/
def measurableMethod (A : Method q) : Prop :=
  ∀ n : ℕ, Measurable fun z : A.Seed × (Fin n → Reply q) =>
    let state := (List.ofFn z.2).foldl A.update (A.initial z.1)
    ((A.query state).2, A.output state)

noncomputable def delayedOracle (p : Params) {Ω : Type} [MeasurableSpace Ω]
    (μ : ProbabilityMeasure Ω) (g : Point p.data → Ω → Point p.data) :
    Oracle (Point p.data) (Reply p.data) where
  Seed _ := Ω
  law := ⟨Measure.infinitePi (fun _ : ℕ => (μ : Measure Ω)), inferInstance⟩
  answer h query seed :=
    let lag := (p.delay h.length).val
    let points := h.map (fun entry => entry.1.2) ++ [query.2]
    (lag, g (points.getD (h.length - lag) query.2) seed)

def admissible (p : Params) (f : Point p.data → ℝ)
    (O : Oracle (Point p.data) (Reply p.data)) : Prop :=
  ConvexOn ℝ Set.univ f ∧
  Differentiable ℝ f ∧
  (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.data.L * ‖x - y‖) ∧
  (∃ xstar, IsMinOn f Set.univ xstar ∧ ‖p.data.x0 - xstar‖ ≤ p.data.R) ∧
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : ProbabilityMeasure Ω)
    (g : Point p.data → Ω → Point p.data),
    IsStochasticGradient (Point p.data) Ω (μ : Measure Ω) f g p.data.σ ∧
    O = delayedOracle p μ g

def riskAtMost {Ω : Type} [MeasurableSpace Ω] (f : Point q → ℝ)
    (X : Ω → Point q) (P : ProbabilityMeasure Ω) (r : ℝ) : Prop :=
  Measurable X ∧
  ∃ xstar, IsMinOn f Set.univ xstar ∧
    Integrable (fun z => f (X z) - f xstar) (P : Measure Ω) ∧
    (∫ z, f (X z) - f xstar ∂(P : Measure Ω)) ≤ r

/-- A method chosen for this schedule and dimension must work for every admissible instance. -/
def informedBound (p : Params) (T : Horizon) (r : ℝ) : Prop :=
  ∃ A : Method p.data, measurableMethod A ∧
    ∀ f O, admissible p f O →
      let X := fun z : A.Seed × ((k : ℕ) → O.Seed k) =>
        execute O A (fun _ => T) z.1 z.2
      riskAtMost f X ⟨(A.law : Measure _).prod (O.law : Measure _), inferInstance⟩ r

/-- Compare to every achievable risk ceiling, even when the infimum is unattained. -/
abbrev spec : OnlineSetup where
  Params := Params
  Public := Data × Horizon
  publicInput p T := (p.data, T)
  Instance u := Point u.1 → ℝ
  Query u := Point u.1
  Reply u := Reply u.1
  Output u := Point u.1
  valid p _ := 0 < p.data.L ∧ 0 ≤ p.data.R ∧ 0 ≤ p.data.σ
  allowedAlgorithm _ := measurableMethod
  admissible p _ := admissible p
  successful p T f run P factor :=
    1 ≤ factor ∧ (∃ r, informedBound p T r) ∧
    ∀ r, informedBound p T r → riskAtMost f (fun z => (run z).1) P (factor * r)

/-- One family, chosen without the schedule, must attain the proposed factors in all games. -/
def competitive (C : ℕ+ → Horizon → ℝ) : Prop :=
  OnlineConvergence spec (fun p T => C p.data.d T)

end LongTails.Setups.AsyncScheduleAdvice
