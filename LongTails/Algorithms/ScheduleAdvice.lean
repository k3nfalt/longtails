import LongTails.Setups.AsyncScheduleAdvice
import LongTails.Algorithms.AcceleratedStochastic
import Mathlib.Algebra.Order.Floor.Ring

open OracleTemplate LongTails.Setups.AsyncScheduleAdvice

namespace LongTails.Algorithms.ScheduleAdvice

noncomputable section

def size (q : Data) (k : ℕ) : ℕ :=
  ⌊q.σ ^ 2 * k ^ 3 / (q.L * q.R) ^ 2⌋₊ + 1

structure Clock where
  k : ℕ
  j : ℕ
  r : ℕ
  born : ℕ

def start : Clock := ⟨1, 0, 0, 0⟩

def close (c : Clock) (t : ℕ) : Clock :=
  if c.j + 1 < c.k then ⟨c.k, c.j + 1, 0, t + 1⟩
  else ⟨2 * c.k, 0, 0, t + 1⟩

def tick (q : Data) (c : Clock) (t lag : ℕ) : Clock :=
  if c.born ≤ t - lag then
    if c.r + 1 < size q c.k then { c with r := c.r + 1 }
    else close c t
  else c

abbrev Tape (q : Data) := ℕ → ℕ → Point q

def record {q : Data} (G : Tape q) (c : Clock) (t : ℕ) (a : Reply q) : Tape q :=
  fun i r => if c.born ≤ t - a.1 ∧ c.k + c.j = i ∧ c.r = r then a.2 else G i r

variable {q : Data}

def avg (G : Tape q) (k j : ℕ) : Point q :=
  (size q k : ℝ)⁻¹ • ∑ r : Fin (size q k), G (k + j) r

def play (G : Tape q) (k : ℕ) : ℕ → Point q × Point q
  | 0 => (q.x0, q.x0)
  | j + 1 =>
    let s := play G k j
    let y := Gradient.acceleratedQuery (j, s)
    let g := avg G k j
    (y - (1 / (2 * q.L)) • g, s.2 - (((j : ℝ) + 1) / (2 * (2 * q.L))) • g)

def probe (G : Tape q) (c : Clock) : Point q :=
  Gradient.acceleratedQuery (c.j, play G c.k c.j)

def report (G : Tape q) (c : Clock) : Point q :=
  if c.k ≤ 6 then q.x0 else (play G (c.k / 2) (c.k / 2)).1

abbrev State (q : Data) := ℕ × Clock × Tape q

def advance (s : State q) (a : Reply q) : State q :=
  (s.1 + 1, tick q s.2.1 s.1 a.1, record s.2.2 s.2.1 s.1 a)

def method (q : Data) : Method q where
  State := State q
  initial _ := (0, start, 0)
  query s := (0, probe s.2.2 s.2.1)
  update := advance
  output s := report s.2.2 s.2.1

def centerMethod (q : Data) : Method q where
  State := Unit
  initial _ := ()
  query _ := (0, q.x0)
  update _ _ := ()
  output _ := q.x0

def server (q : Data) : Method q :=
  if 0 < q.R then method q else centerMethod q

end

end LongTails.Algorithms.ScheduleAdvice
