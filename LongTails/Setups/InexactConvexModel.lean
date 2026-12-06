import LongTails.GaussNewtonOracle
import Mathlib.Analysis.Convex.Function

open OracleTemplate MeasureTheory Set LongTails.GaussNewtonOracle
namespace LongTails.Setups.InexactConvexModel

structure Params where
  n : ℕ
  L : ℝ
  δ : ℝ
  R : ℝ
  N : ℕ

structure Instance (n : ℕ) where
  objective : Vec n → ℝ
  model : Vec n → Vec n → ℝ
  xstar : Vec n

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Instance p.n
  Query p := Vec p.n
  Reply p := Vec p.n → ℝ → Vec p.n
  Output p := Vec p.n
  publicInput p := p
  valid p := 0 < p.L ∧ 0 ≤ p.δ ∧ 0 ≤ p.R ∧ 0 < p.N
  admissible p I O :=
    (∀ x, I.objective I.xstar ≤ I.objective x) ∧ ‖I.xstar‖ ≤ p.R ∧
    (∀ x, ConvexOn ℝ univ (I.model x)) ∧
    (∀ x y, I.model x y ≤ I.objective y + p.δ) ∧
    (∀ x y, I.objective y ≤ I.model x y + p.L/2*‖y-x‖^2 + p.δ) ∧
    ∀ history q seed v a, 0 < a → ∀ w,
      let z := O.answer history q seed v a
      a*I.model q.2 z + ‖z-v‖^2/2 ≤ a*I.model q.2 w + ‖w-v‖^2/2
  successful p I out P := ∀ᵐ ω ∂(P : Measure _),
    I.objective (out ω)-I.objective I.xstar ≤ 2*p.L*p.R^2/((p.N:ℝ)+1)^2 + 2*p.N*p.δ

end LongTails.Setups.InexactConvexModel
