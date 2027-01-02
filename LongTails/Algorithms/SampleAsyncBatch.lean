import LongTails.Setups.SampleDependentAsync
import Mathlib.Probability.Distributions.Uniform

open MeasureTheory OracleTemplate LongTails.Setups.SampleDependentAsync

noncomputable section

namespace LongTails.Algorithms.SampleAsync

abbrev Batch (p : Params) := (Worker p → Bool) × Point p
abbrev Core (p : Params) := ℕ × Point p × Batch p
abbrev Memory (p : Params) := ℕ × Point p
abbrev State (p : Params) := Core p × Memory p

variable {p : Params}

def empty (p : Params) : Batch p := (fun _ => false, 0)

def add (z : Batch p) (r : Reply p) : Batch p :=
  (Function.update z.1 r.1 true, z.2 + if z.1 r.1 then r.2 else 0)

def descent (p : Params) (m : ℕ) (x v : Point p) :=
  x - (1 / p.L) • ((m:ℝ)⁻¹ • v)

def next (m : ℕ) (z : Core p) (r : Reply p) : Core p :=
  let b := add z.2.2 r
  if z.1+1 = m then (0, descent p m z.2.1 b.2, empty p)
  else (z.1+1,z.2.1,b)

def save (x : Point p) (z : Memory p) : Memory p :=
  (z.1-1, if z.1 = 1 then x else z.2)

def step (m : ℕ) (z : State p) (r : Reply p) : State p :=
  (next m z.1 r, save z.1.2.1 z.2)

def method (p : Params) (m K : ℕ) [NeZero K] :
    Algorithm (Point p) (Reply p) (Point p) where
  Seed := Fin K
  law := ⟨(PMF.uniformOfFintype (Fin K)).toMeasure,inferInstance⟩
  State := State p
  initial i := ((0,p.x0,empty p),(i.val*m+1,p.x0))
  query z := (0,z.1.2.1)
  update := step m
  output z := z.2.2

end LongTails.Algorithms.SampleAsync
