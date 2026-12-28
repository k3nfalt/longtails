import LongTails.Setups.CoarseValueStationarity
import LongTails.Algorithms.CorruptedFirstOrderDescent

open OracleTemplate LongTails.Setups.CoarseValueStationarity
open LongTails.Setups.CorruptedFirstOrderNonconvex (Space)

namespace LongTails.Algorithms.CoarseValueSearch

noncomputable section

def width (p : Params) := ⌈Real.sqrt (p.L * min p.η p.Δ) / p.ε⌉₊ + 1

def size (p : Params) := (64 * width p) * (64 * width p)

def stride (p : Params) := p.ε / (8 * p.L)

def dropSize (p : Params) := (size p : ℝ) * (stride p * p.ε) / 32

def move (p : Params) (x u : Space p.d) := x - (stride p / ‖u‖) • u

inductive State (X : Type)
  | anchor (values : List ℝ)
  | check (a : ℝ) (ps : List X) (x : X) (values : List ℝ)
  | walk (a : ℝ) (ps : List X) (x y : X) (i v : ℕ)
  | done (y : X)

def output (p : Params) : State (Space p.d) → Space p.d
  | .anchor _ => p.x0
  | .check _ _ x _ => x
  | .walk _ _ _ y _ _ | .done y => y

def pass (p : Params) (a : ℝ) (j : ℕ) (vs : List ℝ) : Prop :=
  if p.η ≤ p.Δ then
    CorruptedFirstOrderDescent.startingBound vs (width p) p.η ≤ a - j * dropSize p + 2 * p.η
  else j = 0

def advance (p : Params) (s : State (Space p.d)) (r : ℝ × Space p.d) :
    State (Space p.d) := by
  classical
  exact match s with
  | .done y => .done y
  | .anchor vs =>
    if vs.length < 2 * p.k then .anchor (r.1 :: vs)
    else .check (CorruptedFirstOrderDescent.startingBound (r.1 :: vs) p.k p.η) [] p.x0 []
  | .check a ps x vs =>
    if vs.length < 2 * width p then .check a ps x (r.1 :: vs)
    else if pass p a ps.length (r.1 :: vs) then .walk a ps x x 0 0
    else match ps with
      | [] => .check a [] x []
      | y :: ys => .check a ys y []
  | .walk a ps x y i v =>
    if ‖r.2‖ ≤ 3 * p.ε / 4 then
      if p.k ≤ v then .done y else .walk a ps x y i (v + 1)
    else if 0 < v then .walk a ps x y i (v - 1)
    else
      let z := move p y r.2
      if i + 1 < size p then .walk a ps x z (i + 1) 0
      else .check a (x :: ps) z []

def algorithm (p : Params) : Algorithm (Space p.d) (ℝ × Space p.d) (Space p.d) where
  State := State (Space p.d)
  initial := fun _ => .anchor []
  query := fun s => (0, output p s)
  update := advance p
  output := output p

end

end LongTails.Algorithms.CoarseValueSearch
