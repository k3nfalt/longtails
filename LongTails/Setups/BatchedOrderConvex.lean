import LongTails.Setups.StochasticGeneralizedSmoothAndConvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

open MeasureTheory OracleTemplate
open scoped ENNReal

namespace LongTails.Setups.BatchedOrderConvex

structure Params where
  d : ℕ
  R : NNReal
  L : ℝ
  G : ℝ
  r : NNReal
  B : ℕ
  ε : ℝ
  δ : ℝ

noncomputable def Params.q (p : Params) : ℝ≥0∞ := (p.r : ℝ≥0∞)⁻¹

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)
abbrev Ball (p : Params) := Metric.closedBall (0 : Point p) p.R
abbrev Query (p : Params) := Option (Ball p × Ball p)
abbrev Reply := Option Bool
abbrev History (p : Params) := List ((Fin 1 × Query p) × Reply)

def blockLength (p : Params) (h : History p) : ℕ :=
  min (min p.B (h.length + 1)) ((h.reverse.takeWhile (fun s => s.1.2.isNone)).length + 1)

def prefixTape {Ξ : Type} (s : ℕ → Ξ) (k : ℕ) (j : Fin (k + 1)) : Ξ := s (k - j.val)

noncomputable def orderOracle (p : Params) {Ξ : Type} [MeasurableSpace Ξ]
    (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ) : Oracle (Query p) Reply where
  Seed k := Fin (k + 1) → Ξ
  law := P.map prefixTape
  answer h query z := do
    let (x, y) ← query.2
    let sample := fun j : Fin (blockLength p h) =>
      z ⟨j.val, j.isLt.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    return decide (∑ j, loss x (sample j) ≤ ∑ j, loss y (sample j))

def regular (p : Params) : Prop :=
  0 < p.d ∧ 0 < p.R ∧ 0 < p.L ∧ 0 ≤ p.G ∧ 1 < p.q ∧
    0 < p.B ∧ 0 < p.ε ∧ 0 < p.δ ∧ p.δ < 1

def admissible (p : Params) (f : Point p → ℝ) (o : Oracle (Query p) Reply) : Prop :=
  ConvexOn ℝ (Metric.closedBall 0 p.R) f ∧
    (∀ x y : Ball p, |f x - f y| ≤ p.L * dist x y) ∧
    ∃ (Ξ : Type) (_ : MeasurableSpace Ξ) (ν : ProbabilityMeasure Ξ)
      (P : ProbabilityMeasure (ℕ → Ξ)) (loss : Ball p → Ξ → ℝ),
      StochasticGeneralizedSmoothAndConvex.IID (fun k (s : ℕ → Ξ) => s k) ν P ∧
      Measurable (Function.uncurry loss) ∧
      (∀ x, Integrable (loss x) ν ∧ ∫ ξ, loss x ξ ∂(ν : Measure Ξ) = f x) ∧
      (∀ x y, eLpNorm (fun ξ => loss x ξ - loss y ξ - (f x - f y)) p.q (ν : Measure Ξ) ≤
        ENNReal.ofReal (p.G * dist x y)) ∧
      o = orderOracle p P loss

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → ℝ
  Query := Query
  Reply _ := Reply
  Output p := Ball p
  publicInput := id
  valid p := regular p ∧ (p.L * p.R ≤ p.ε ∨
    2 ^ 28 * p.G * p.R ≤ p.ε * (p.B : ℝ) ^ (1 - (p.r : ℝ)))
  admissible := admissible
  successful p f out P := Measurable out ∧ ∃ u : Ball p, IsMinOn f (Metric.closedBall 0 p.R) u.val ∧
    1 - p.δ ≤ (P : Measure _).real {ω | f (out ω).val - f u.val ≤ p.ε}

end LongTails.Setups.BatchedOrderConvex
