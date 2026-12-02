import LongTails.Setups.GeneralizedSmoothConvexFull
import LongTails.Setups.SegmentGeneralizedSmoothConvex
import Mathlib.Order.Filter.Germ.Basic

namespace LongTails.Setups.LocalGeneralizedSmoothConvex

open OracleTemplate MeasureTheory
open GeneralizedSmoothConvexFull (Params)

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

abbrev Reply (d : ℕ) := Filter.Germ (nhds (0 : Space d)) ℝ

def atPoint {d : ℕ} (f : Space d → ℝ) (x : Space d) : Reply d :=
  Filter.Germ.ofFun (fun v => f (x + v))

noncomputable abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance p := Space p.d → ℝ
  Query p := Space p.d
  Reply p := Reply p.d
  Output p := Space p.d
  publicInput p := p
  valid p := 0 < p.L0 ∧ 0 ≤ p.L1 ∧ 0 < p.R ∧ 0 < p.ε ∧
    p.ε ≤ p.L0 * p.R^2 / 16 ∧
    16 * ⌈17592186044416 * (1 + p.L1 * p.R + Real.sqrt (p.L0 * p.R^2 / p.ε))^5⌉₊ ≤ p.d
  admissible p f O := SegmentGeneralizedSmoothConvex.Regular p.L0 p.L1 f ∧
    (∀ h seed x, O.answer h (0,x) seed = atPoint f x) ∧
    ∃ u, IsMinOn f Set.univ u ∧ ‖p.x0-u‖ ≤ p.R
  successful p f out P := ∃ u, IsMinOn f Set.univ u ∧
    Integrable (fun ω => f (out ω) - f u) (P : Measure _) ∧
    (∫ ω, f (out ω) - f u ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.LocalGeneralizedSmoothConvex
