import LongTails.Algorithms.BatchedOrderTournament
import LongTails.Algorithms.ComparisonOrth
import LongTails.Setups.BatchedOrderConvex

open OracleTemplate
open LongTails.Setups.BatchedOrderConvex
open scoped RealInnerProductSpace Classical

namespace LongTails.Algorithms.BatchedOrderFrame

open QueryPlan BatchedOrderTournament

noncomputable def scores {d s : ℕ} [NeZero s] (V : Fin s → ComparisonOrth.Pt d) (r : Fin s → ℝ)
    (x : ComparisonOrth.Pt d) : ℝ :=
  (Finset.univ : Finset (Fin s)).sup' (by classical
    exact Finset.univ_nonempty) (fun j => |⟪x, V j⟫ - r j|)

noncomputable def fit {d s : ℕ} [NeZero s] (V : Fin s → ComparisonOrth.Pt d) (r : Fin s → ℝ)
    (κ : ℝ) : ComparisonOrth.Pt d :=
  if h : ∃ x ∈ Metric.closedBall 0 (2 * κ), IsMinOn (scores V r) (Metric.closedBall 0 (2 * κ)) x
  then h.choose else 0

def matrixPlan {Q : Type} (s : ℕ) (probe : Fin s → Fin s → Q) :
    QueryPlan Q Bool (Fin s → Fin s → Bool) (1 * s * s) :=
  map (fun rows i j => if i = j then false else (rows.getD i.val []).getD j.val false)
    (traverse s fun i => traverse s fun j => .ask (probe i j) .done)

noncomputable def ratioPlan {Q : Type} (query : ℝ → Q) (k : ℕ) :
    QueryPlan Q Bool ℝ (1 * k) :=
  map (fun I => (I.1 + I.2) / 2)
    (ComparisonOrth.iteratePlan 1 k (fun I : ℝ × ℝ =>
      let u := (I.1 + I.2) / 2
      .ask (query u) (fun bit => .done (if bit then (u, I.2) else (I.1, u)))) (-2, 2))

noncomputable def directionPlan {Q : Type} {d s : ℕ} [NeZero s]
    (V : Fin s → ComparisonOrth.Pt d) (probe : ComparisonOrth.Pt d → Q) (κ : ℝ) (k : ℕ) :
    QueryPlan Q Bool (ComparisonOrth.Pt d) ((1 * k) * s + 1 * s * s) :=
  bind (matrixPlan s (fun i j => probe (V i - V j))) fun wins =>
    let j := winner wins
    map (fun ratios => fit V (fun i => ratios.getD i.val 0) κ)
      (traverse s (fun i => ratioPlan (fun t => probe (V i - t • V j)) k))

end LongTails.Algorithms.BatchedOrderFrame
