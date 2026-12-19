import LongTails.TemplateOnline
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact

namespace LongTails.Setups.OnlineDynamicRegret

open OracleTemplate

structure Params where
  d : ℕ
  K : Set (EuclideanSpace ℝ (Fin d))
  x0 : K
  D : ℝ
  G : ℝ
  V : ℝ

structure Public extends Params where
  T : Horizon

abbrev spec : OnlineSetup where
  Params := Params
  Public := Public
  Instance p := ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ
  Query p := p.K
  Reply p := EuclideanSpace ℝ (Fin p.d)
  Output _ := Unit
  publicInput p T := { toParams := p, T := T }
  valid p T :=
    Convex ℝ p.K ∧ IsCompact p.K ∧ 0 < T ∧ 0 < p.D ∧ 0 < p.G ∧ 0 ≤ p.V ∧
      ∀ x ∈ p.K, ∀ y ∈ p.K, ‖x - y‖ ≤ p.D
  admissible p _ losses oracle :=
    (∀ t, ConvexOn ℝ p.K (losses t) ∧
      ∀ x ∈ p.K, HasGradientAt (losses t) (gradient (losses t) x) x ∧
        ‖gradient (losses t) x‖ ≤ p.G) ∧
    ∀ history query seed,
      oracle.answer history query seed = gradient (losses history.length) query.2
  successful p T losses result _ bound :=
    ∀ ω, let trace := (result ω).2
      let xs := trace.map fun e => e.1.2
      ∀ u : ℕ → p.K,
        (∑ t ∈ Finset.range (T - 1), ‖(u (t + 1)).1 - (u t).1‖) ≤ p.V →
        (∑ t ∈ Finset.range T, losses t (xs.getD t p.x0)) -
          ∑ t ∈ Finset.range T, losses t (u t).1 ≤ bound

end LongTails.Setups.OnlineDynamicRegret
