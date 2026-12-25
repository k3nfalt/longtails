import LongTails.Setups.CorruptedValuePrecision
import LongTails.Algorithms.CorruptedFirstOrderDescent

open OracleTemplate
open LongTails.Setups.CorruptedFirstOrderNonconvex hiding Params spec accurate
open LongTails.Setups.CorruptedValuePrecision

namespace LongTails.Algorithms.PrecisionRecovery

noncomputable section

def scale (p : Params) (z : ℝ) := p.L * z / p.ε ^ 2

def width (p : Params) := 1 + Real.sqrt (p.L * min p.η p.Δ) / p.ε

def batch (p : Params) := ⌈width p⌉₊

def ratio (p : Params) := width p / (width p + p.k)

def move (p : Params) (r : ℝ) (x u : Space p.d) :=
  x - (r * p.ε / (4 * p.L * ‖u‖)) • u

def estimate (p : Params) (vs : List ℝ) (k : ℕ) :=
  scale p (CorruptedFirstOrderDescent.startingBound vs k p.η - 3 * p.η)

structure Frame (X : Type) where
  x : X
  a : ℝ

inductive Core (X : Type)
  | free (x : X)
  | start (vs : List ℝ)
  | probe (ps : List (Frame X)) (y : Frame X) (vs : List ℝ)
  | walk (ps : List (Frame X)) (y : Frame X) (a : ℝ) (x : X) (j : ℕ)

def point (p : Params) : Core (Space p.d) → Space p.d
  | .free x | .walk _ _ _ x _ => x
  | .start _ => p.x0
  | .probe _ y _ => y.x

def initial (p : Params) : Core (Space p.d) :=
  if p.η ≤ p.Δ then .start [] else .free p.x0

def advance (p : Params) (s : Core (Space p.d)) (v : ℝ × Space p.d) :
    Core (Space p.d) :=
  let b := batch p
  match s with
  | .free x => .free (move p (ratio p) x v.2)
  | .start vs =>
    let ws := v.1 :: vs
    if ws.length < 2 * p.k + 1 then .start ws
    else .probe [] ⟨p.x0, estimate p ws p.k⟩ []
  | .probe ps y vs =>
    let ws := v.1 :: vs
    if ws.length < 2 * b + 1 then .probe ps y ws
    else
      let z := estimate p ws b
      if y.a + 8 * (b : ℝ) ^ 2 < z then
        match ps with
        | [] => .probe [] y []
        | w :: tail => .probe tail w []
      else .walk ps y (z - b / 32) y.x 0
  | .walk ps y a x j =>
    let w := move p 1 x v.2
    if j + 1 < b then .walk ps y a w (j + 1)
    else .probe (y :: ps) ⟨w, a⟩ []

inductive State (X : Type)
  | active (s : Core X) (votes : ℕ)
  | done (x : X)

def output (p : Params) : State (Space p.d) → Space p.d
  | .active s _ => point p s
  | .done x => x

def update (p : Params) (s : State (Space p.d)) (v : ℝ × Space p.d) : State (Space p.d) :=
  match s with
  | .done x => .done x
  | .active c n =>
    if ‖v.2‖ ≤ 3 * p.ε / 4 then
      if p.k ≤ n then .done (point p c) else .active c (n + 1)
    else if 0 < n then .active c (n - 1)
    else .active (advance p c v) 0

def algorithm (p : Params) : Algorithm (Space p.d) (ℝ × Space p.d) (Space p.d) where
  State := State (Space p.d)
  initial := fun _ => .active (initial p) 0
  query := fun s => (0, output p s)
  update := update p
  output := output p

end

end LongTails.Algorithms.PrecisionRecovery
