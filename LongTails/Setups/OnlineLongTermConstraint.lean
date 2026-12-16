import LongTails.TemplateOnline
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Compactness.Compact

namespace LongTails.Setups.OnlineLongTermConstraint

open OracleTemplate

structure Params where
  d : ℕ
  K : Set (EuclideanSpace ℝ (Fin d))
  x0 : K
  D : ℝ
  G : ℝ
  H : ℝ
  c : ℝ

structure Public extends Params where
  T : Horizon

abbrev spec : OnlineSetup where
  Params := Params
  Public := Public
  Instance p := (ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ) ×
    (ℕ → EuclideanSpace ℝ (Fin p.d) → ℝ)
  Query p := p.K
  Reply p := EuclideanSpace ℝ (Fin p.d) × EuclideanSpace ℝ (Fin p.d) × ℝ
  Output _ := Unit
  publicInput p T := { toParams := p, T := T }
  valid p T :=
    Convex ℝ p.K ∧ IsCompact p.K ∧ 0 < T ∧ 0 < p.D ∧ 0 < p.G ∧ 0 < p.H ∧ 0 < p.c ∧
      ∀ x ∈ p.K, ∀ y ∈ p.K, ‖x - y‖ ≤ p.D
  admissible p _ I oracle :=
    (∀ t, ConvexOn ℝ p.K (I.1 t) ∧
      ∀ x ∈ p.K, HasGradientAt (I.1 t) (gradient (I.1 t) x) x ∧
        ‖gradient (I.1 t) x‖ ≤ p.G) ∧
    (∀ t, ConvexOn ℝ p.K (I.2 t) ∧
      ∀ x ∈ p.K, HasGradientAt (I.2 t) (gradient (I.2 t) x) x ∧
        ‖gradient (I.2 t) x‖ ≤ p.H) ∧
    (∃ xfeas ∈ p.K, ∀ t, I.2 t xfeas ≤ -p.c) ∧
    ∀ history query seed,
      oracle.answer history query seed =
        (gradient (I.1 history.length) query.2,
         gradient (I.2 history.length) query.2,
         I.2 history.length query.2)
  successful p T I result _ bound :=
    ∀ ω, let trace := (result ω).2
      let xs := trace.map fun e => e.1.2
      ∀ u ∈ p.K,
        (∑ t ∈ Finset.range T, I.1 t (xs.getD t p.x0)) -
            ∑ t ∈ Finset.range T, I.1 t u ≤ bound ∧
          (∑ t ∈ Finset.range T, max (I.2 t (xs.getD t p.x0)) 0) ≤ bound

end LongTails.Setups.OnlineLongTermConstraint
