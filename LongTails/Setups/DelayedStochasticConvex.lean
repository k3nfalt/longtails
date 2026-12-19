import LongTails.Template
import LongTails.Setups.StochasticSmoothAndConvex
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Probability.ProductMeasure

open MeasureTheory

namespace LongTails.Setups.DelayedStochasticConvex

open OracleTemplate
open LongTails.Setups.StochasticSmoothAndConvex (IsStochasticGradient)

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
  τ : ℕ

attribute [instance] Params.normedE Params.linearE Params.completeE
  Params.measurableE Params.borelE Params.countableE Params.measurableΩ

def stalePoint {E : Type*} (x0 : E) (h : List ((Fin 1 × E) × E)) (x : E) : ℕ → E
  | 0 => x
  | k + 1 => match h.reverse.drop k with
             | [] => x0
             | (q, _) :: _ => q.2

lemma stalePoint_zero {E : Type*} (x0 : E) (h : List ((Fin 1 × E) × E)) (x : E) :
    stalePoint x0 h x 0 = x := rfl

lemma stalePoint_succ {E : Type*} (x0 : E) (h : List ((Fin 1 × E) × E))
    (q : Fin 1 × E) (r x : E) (k : ℕ) :
    stalePoint x0 (h ++ [(q, r)]) x (k + 1) = stalePoint x0 h q.2 k := by
  cases k <;> simp [stalePoint, List.reverse_append]

lemma stalePoint_succ_of_query_eq {E : Type*} (x0 : E) (h : List ((Fin 1 × E) × E))
    (q : Fin 1 × E) (r x : E) (k : ℕ) (hx : q.2 = x) :
    stalePoint x0 (h ++ [(q, r)]) x (k + 1) = stalePoint x0 h x k := by
  rw [stalePoint_succ, hx]

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := p.E → ℝ
  Query p := p.E
  Reply p := p.E
  Output p := p.E
  publicInput p := p
  valid q := 0 < q.L ∧ 0 ≤ q.R ∧ 0 ≤ q.σ ∧ 0 < q.ε
  admissible q f O :=
    ∃ (k : ℕ) (oracle : q.E → q.Ω → q.E) (p : ProbabilityMeasure q.Ω),
      k ≤ q.τ ∧
      O = { Seed := fun _ => q.Ω
            law := ⟨Measure.infinitePi (fun _ : ℕ => (p : Measure q.Ω)), inferInstance⟩
            answer := fun h (_, x) seed => oracle (stalePoint q.x0 h x k) seed } ∧
      ConvexOn ℝ Set.univ f ∧
      (∀ x, HasGradientAt f (gradient f x) x) ∧
      (∀ x y, ‖gradient f x - gradient f y‖ ≤ q.L * ‖x - y‖) ∧
      (∃ xstar, IsMinOn f Set.univ xstar ∧ ‖q.x0 - xstar‖ ≤ q.R) ∧
      IsStochasticGradient q.E q.Ω p f oracle q.σ
  successful q f output P :=
    Measurable output ∧
    ∃ xstar, IsMinOn f Set.univ xstar ∧
      Integrable (fun ω => f (output ω) - f xstar) (P : Measure _) ∧
      (∫ ω, f (output ω) - f xstar ∂(P : Measure _)) ≤ q.ε

end LongTails.Setups.DelayedStochasticConvex
