import LongTails.Setups.ValuePrecisionStationarity
import LongTails.Algorithms.CorruptedFirstOrderDescent

open OracleTemplate LongTails.Setups.ValuePrecisionStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)
open LongTails.Algorithms.CorruptedFirstOrderDescent (startingBound)

namespace LongTails.Algorithms.PrecisionDescent

noncomputable section

def width (p : Params) := ⌈Real.sqrt (p.L * min p.η p.Δ) / p.ε⌉₊ + 1

def span (p : Params) := 512 * width p ^ 2

def unitCost (p : Params) := p.ε ^ 2 / p.L

def dropSize (p : Params) := (width p : ℝ) ^ 2 * unitCost p

def move (p : Params) (x u : Space p.d) := x - (p.ε / (8 * p.L * ‖u‖)) • u

inductive State (X : Type)
  | init (vs : List ℝ)
  | check (a : ℝ) (ps : List X) (x : X) (vs : List ℝ)
  | run (a : ℝ) (ps : List X) (y : X) (n votes : ℕ)
  | done (x : X)

def output (p : Params) : State (Space p.d) → Space p.d
  | .init _ => p.x0
  | .check _ _ x _ | .run _ _ x _ _ | .done x => x

def pass (p : Params) (a : ℝ) (j : ℕ) (vs : List ℝ) : Prop :=
  if p.Δ ≤ p.η then j = 0 else
    startingBound vs (width p) p.η ≤ a - j * dropSize p + 2 * p.η

def advance (p : Params) (s : State (Space p.d)) (r : ℝ × Space p.d) :
    State (Space p.d) := by
  classical
  exact match s with
  | .done x => .done x
  | .init vs =>
    if (r.1 :: vs).length < 2 * p.k + 1 then .init (r.1 :: vs)
    else .check (startingBound (r.1 :: vs) p.k p.η) [] p.x0 []
  | .check a ps x vs =>
    if (r.1 :: vs).length < 2 * width p + 1 then .check a ps x (r.1 :: vs)
    else if pass p a ps.length (r.1 :: vs) then .run a (x :: ps) x 0 0
    else match ps with
    | [] => .check a [] x []
    | y :: ys => .check a ys y []
  | .run a ps y n v =>
    if ‖r.2‖ ≤ 3 * p.ε / 4 then
      if p.k ≤ v then .done y else .run a ps y n (v+1)
    else if 0 < v then .run a ps y n (v-1)
    else if n+1 < span p then .run a ps (move p y r.2) (n+1) 0
    else .check a ps (move p y r.2) []

def algorithm (p : Params) :
    Algorithm (Space p.d) (ℝ × Space p.d) (Space p.d) where
  State := State (Space p.d)
  initial := fun _ => .init []
  query := fun s => (0, output p s)
  update := advance p
  output := output p

end
end LongTails.Algorithms.PrecisionDescent
