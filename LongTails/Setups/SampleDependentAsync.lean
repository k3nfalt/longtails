import LongTails.Setups.StochasticGeneralizedSmoothAndConvex
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import LongTails.TemplateLowerBound
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.PNat.Defs

open MeasureTheory

noncomputable section

namespace LongTails.Setups.SampleDependentAsync

open OracleTemplate
open LongTails.Setups.StochasticGeneralizedSmoothAndConvex (IID)
open LongTails.Setups.StochasticSmoothAndConvex (IsStochasticGradient)

structure Params where
  W : ℕ+
  d : ℕ+
  L : ℝ
  Δ : ℝ
  σ : ℝ
  G : ℝ
  ε : ℝ
  x0 : EuclideanSpace ℝ (Fin d)

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)
abbrev Worker (p : Params) := Fin p.W
abbrev Reply (p : Params) := Worker p × Point p
abbrev Event (p : Params) := Point p × Worker p

variable {p : Params} {Ω : Type} [MeasurableSpace Ω]

def pending : (past : List (Event p)) → Point p → Worker p →
    Point p × Fin (p.W.val + past.length)
  | [], x, i => (x, i)
  | (y, j) :: past, x, i =>
      if i = j then (x, Fin.last (p.W.val + past.length))
      else
        let job := pending past y i
        (job.1, job.2.castSucc)

abbrev View (p : Params) (Ω : Type) (n : ℕ) :=
  (Fin n → Event p) × Point p × (Fin (p.W.val + n) → Ω)

abbrev Scheduler (p : Params) (Ω : Type) := (n : ℕ) → View p Ω n → Worker p

def prefixes (p : Params) (s : ℕ → Ω) (n : ℕ) (j : Fin (p.W.val + n)) : Ω :=
  s j.val

def workers (P : ProbabilityMeasure (ℕ → Ω)) (g : Point p → Ω → Point p)
    (choose : Scheduler p Ω) : Oracle (Point p) (Reply p) where
  Seed n := Fin (p.W.val + n) → Ω
  law := P.map (prefixes p)
  answer history query draws :=
    let past := (history.map fun e => (e.1.2, e.2.1)).reverse
    let samples : Fin (p.W.val + past.length) → Ω := by
      simpa only [past, List.length_reverse, List.length_map] using draws
    let i := choose past.length (past.get, query.2, samples)
    let job := pending past query.2 i
    (i, g job.1 (samples job.2))

def measurableServer (A : Algorithm (Point p) (Reply p) (Point p)) : Prop :=
  ∀ n : ℕ, Measurable fun z : A.Seed × (Fin n → Reply p) =>
    let state := (List.ofFn z.2).foldl A.update (A.initial z.1)
    ((A.query state).2, A.output state)

abbrev spec : Setup where
  Params := Params
  Public := Params
  publicInput p := p
  Instance p := Point p → ℝ
  Query := Point
  Reply := Reply
  Output := Point
  valid p := 0 < p.L ∧ 0 ≤ p.Δ ∧ 0 ≤ p.σ ∧ 0 < p.G ∧ 0 < p.ε
  allowedAlgorithm _ := measurableServer
  admissible p f O :=
    Differentiable ℝ f ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖) ∧
    (∃ lower : ℝ, (∀ x, lower ≤ f x) ∧ f p.x0 - lower ≤ p.Δ) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : ProbabilityMeasure Ω)
      (P : ProbabilityMeasure (ℕ → Ω)) (g : Point p → Ω → Point p) (choose : Scheduler p Ω),
      IID (fun k (s : ℕ → Ω) => s k) (μ : Measure Ω) (P : Measure _) ∧
      IsStochasticGradient (Point p) Ω (μ : Measure Ω) f g p.σ ∧
      (∀ x z, ‖g x z‖ ≤ p.G) ∧
      (∀ n, Measurable (choose n)) ∧ O = workers P g choose
  successful p f output P :=
    Measurable output ∧
    Integrable (fun ω => ‖gradient f (output ω)‖^2) (P : Measure _) ∧
    (∫ ω, ‖gradient f (output ω)‖^2 ∂(P : Measure _)) ≤ p.ε^2

end LongTails.Setups.SampleDependentAsync
