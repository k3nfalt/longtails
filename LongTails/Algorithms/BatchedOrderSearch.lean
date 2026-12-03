import LongTails.Algorithms.BatchedOrderGrid
import LongTails.Algorithms.BatchedOrderSampling
import Mathlib.Analysis.Convex.Hull

open OracleTemplate QueryPlan
open LongTails.Setups.BatchedOrderConvex
open scoped RealInnerProductSpace Classical

namespace LongTails.Algorithms.BatchedOrderSearch

open BatchedOrderFrame BatchedOrderGrid BatchedOrderTournament

def Center {d : ℕ} (S : Finset (ComparisonOrth.Pt d)) (x : ComparisonOrth.Pt d) : Prop :=
  ∀ T : Finset (ComparisonOrth.Pt d), T ⊆ S →
    (S \ T).card ≤ (S.card-1)/(d+1) → x ∈ convexHull ℝ (T : Set (ComparisonOrth.Pt d))

noncomputable def center {d : ℕ} (S : Finset (ComparisonOrth.Pt d)) : ComparisonOrth.Pt d :=
  if h : ∃ x, Center S x then h.choose else 0

noncomputable def cut {d : ℕ} (S : Finset (ComparisonOrth.Pt d)) (z v : ComparisonOrth.Pt d) :=
  S.filter (fun x => ⟪v,x-z⟫ < 0)

abbrev Action (p : Params) := Sum (Ball p) (Ball p × Ball p)
abbrev State (p : Params) := Finset (Point p) × List (Ball p)

def pair {p : Params} : Action p → Ball p × Ball p
  | .inl z => (z,z)
  | .inr q => q

def liftOrder {p : Params} {J U : Type} :
    {k : ℕ} → QueryPlan (Ball p × Ball p) Bool U k → QueryPlan (Action p) (J × Bool) U k
  | _, .done u => .done u
  | _, .ask q f => .ask (.inr q) (fun b => liftOrder (f b.2))

structure Config (p : Params) (s : ℕ) where
  V : Fin s → Point p
  mesh : Finset (Point p)
  κ : ℝ
  ρ : ℝ
  h : ℝ
  k : ℕ

noncomputable def base (p : Params) (ρ : ℝ) (z : Ball p) : Point p := (1-ρ/p.R) • z.val

noncomputable def stage {p : Params} {s J : ℕ} [NeZero s] (c : Config p s) (state : State p) :
    QueryPlan (Action p) (Grid p.d J × Bool) (State p) (((1*c.k)*s+1*s*s)+1) :=
  let z := feasible p (center state.1)
  .ask (.inl z) (fun j =>
    let y := interior (base p c.ρ z) c.h j.1
    map (fun v => (cut state.1 z.val v,z :: state.2))
      (liftOrder (directionPlan c.V (probe p y (c.h/(4*(p.d+1 : ℝ)))) c.κ c.k)))

noncomputable def select {p : Params} {J : Type} (K : ℕ) [NeZero K] (state : State p) :
    QueryPlan (Action p) (J × Bool) (Ball p) (1*K*K) :=
  let z := fun i : Fin K => state.2.getD i.val (feasible p 0)
  map (fun w => z (winner w)) (liftOrder (matrixPlan K (fun i j => (z i,z j))))

noncomputable def plan {p : Params} {s J K : ℕ} [NeZero s] [NeZero K] (c : Config p s) :
    QueryPlan (Action p) (Grid p.d J × Bool) (Ball p) (1*K*K+(((1*c.k)*s+1*s*s)+1)*K) :=
  bind (ComparisonOrth.iteratePlan _ K (stage (J := J) c) (c.mesh, [])) (select K)

noncomputable def algorithm {p : Params} {s J K : ℕ} [NeZero s] [NeZero K] (c : Config p s)
    (b m : ℕ) (law : MeasureTheory.ProbabilityMeasure (ℕ → Grid p.d J)) :
    OracleTemplate.Algorithm (Query p) Reply (Ball p) :=
  QueryPlan.algorithm law none (feasible p 0) _ (fun jitter =>
    BatchedOrderSampling.expand b m pair jitter 0 (plan (K := K) c))

noncomputable def origin (p : Params) : OracleTemplate.Algorithm (Query p) Reply (Ball p) where
  State := Unit
  initial _ := ()
  query _ := (0,none)
  update _ _ := ()
  output _ := feasible p 0

end LongTails.Algorithms.BatchedOrderSearch
