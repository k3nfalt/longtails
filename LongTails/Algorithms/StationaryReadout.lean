import LongTails.Setups.DeterministicStationarity3D

namespace LongTails.Algorithms.StationaryReadout

open LongTails.Setups.DeterministicStationarity3D OracleTemplate

noncomputable section

structure Reading where
  x : Point
  v : ℝ
  g : Point

def Reading.back (a : Reading) := a.x - a.g
def Reading.front (a : Reading) := a.x + a.g
def Reading.low (a : Reading) := a.v - ‖a.g‖ ^ 2 / 2
def Reading.high (a : Reading) := a.v + ‖a.g‖ ^ 2 / 2

def slack (a b : Reading) : ℝ :=
  b.low - a.high + ‖a.front - b.back‖ ^ 2 / 4

def offset (a b : Reading) (q : ℝ) : Point :=
  (1 - q) • b.g + (q / 2) • (a.front - b.back)

def candidate (a b : Reading) (q : ℝ) := b.back + offset a b q

def score (a b : Reading) (q r : ℝ) : ℝ :=
  ‖offset a b q‖ ^ 2 / r + 2 * q * slack a b / (1 - r)

def advance (a : Reading) := a.x - (147 / 100 : ℝ) • a.g

def extend (a b : Reading) := b.x - (145 / 100 : ℝ) • b.g - (1 / 20 : ℝ) • a.g

inductive State where
  | start (x : Point)
  | last (a : Reading)
  | half (a b : Reading)
  | done (x : Point)

def query : State → Point
  | .start x | .done x => x
  | .last a => advance a
  | .half a b => extend a b

def finish : State → Point
  | .start x | .done x => x
  | .last a | .half _ a => a.x - (15 / 13 : ℝ) • a.g

def update (ε : ℝ) (s : State) (reply : ℝ × Point) : State :=
  let b : Reading := ⟨query s, reply.1, reply.2⟩
  match s with
  | .done x => .done x
  | .start x => if ‖b.g‖ ≤ ε then .done x else .last b
  | .last a =>
    if ‖b.g‖ ≤ ε then .done b.x else
    if score b a (61/100) (43/100) ≤ ε ^ 2 then .done (candidate b a (61/100)) else .half a b
  | .half _ a =>
    if ‖b.g‖ ≤ ε then .done b.x else
    if score b a (61/100) (43/100) ≤ ε ^ 2 then .done (candidate b a (61/100)) else .last b

def method (p : Params) : Algorithm Point (ℝ × Point) Point where
  State := State
  initial _ := .start p.x0
  query s := (0, query s)
  update := update p.ε
  output := finish

end

end LongTails.Algorithms.StationaryReadout
