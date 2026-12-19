import LongTails.Algorithms.FeedbackPackets
import LongTails.Setups.TimedErrorFeedback
import Mathlib.Analysis.SpecialFunctions.Sqrt

namespace LongTails.Algorithms.TimedErrorFeedback

open LongTails.Setups.TimedErrorFeedback
open LongTails.Algorithms.FeedbackPackets
open DistributedTemplate MeasureTheory

noncomputable section

structure Config where
  N : ℕ
  m : ℕ
  s : ℝ

def configure (p : Params) (N m : ℕ) : Config :=
  ⟨N, m, p.L * p.R / (16 * Real.sqrt ((N : ℝ) * (p.d + 1 : ℝ)))⟩

def bound (p : Params) (c : Config) := 64 * c.N * (p.d + 1)

def spacing (c : Config) (k : ℕ) : ℝ := c.s / ((k : ℝ) + 1)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Momentum (E : Type) where
  k : ℕ
  x : E
  z : E

def mass (k : ℕ) : ℝ := (k : ℝ) * (k + 1) / 2

def center (s : Momentum E) : E :=
  (mass (s.k + 1))⁻¹ • (mass s.k • s.x + ((s.k : ℝ) + 1) • s.z)

def advance (L : ℝ) (s : Momentum E) (h : E) : Momentum E :=
  let a := (s.k : ℝ) + 1
  let z := s.z - (a / (4 * L)) • h
  ⟨s.k + 1, center s + (a / mass (s.k + 1)) • (z - s.z), z⟩

def filterSum (m : ℕ) (S : Data E) : E :=
  (m : ℝ)⁻¹ • ∑ i ∈ Finset.range m, ((2 : ℝ) • S (m + i) - S (2 * i + 1))

def estimate (m : ℕ) (S : Data E) : E := (2 * (m : ℝ))⁻¹ • filterSum m S

def quant {d : ℕ} (s : ℝ) (x : Vec d) : Code d := fun j => ⌊x j / s⌋

def liftCode {d : ℕ} (s : ℝ) (z : Code d) : Vec d :=
  WithLp.toLp 2 (fun j => s * (z j : ℝ))

structure Frame (p : Params) where
  a : Momentum (Point p)
  Q : Duo (Point p)
  v : Duo (Point p)

variable {p : Params}

def start (p : Params) : Frame p := ⟨⟨0,0,0⟩,0,0⟩

def request (c : Config) (w : Frame p) : Request (Point p) := (center w.a, 2*c.m)

def innovation (c : Config) (w : Frame p) (i : Fin 2) (S : Data (Point p)) : Code p.d :=
  quant (spacing c w.a.k) (estimate c.m S - w.Q i - w.v i)

def slopes (c : Config) (w : Frame p) (q : Duo (Code p.d)) : Duo (Point p) :=
  fun i => w.v i + liftCode (spacing c w.a.k) (q i)

def next (c : Config) (w : Frame p) (q : Duo (Code p.d)) : Frame p :=
  let v := slopes c w q
  ⟨advance p.L w.a (v 0 + v 1), w.Q + v, v⟩

def left (c : Config) (w : Frame p) (own : Code p.d) (bits : Packet) : Frame p :=
  next c w ![own, unpack (bound p c) w.a.k own bits]

def right (c : Config) (w : Frame p) (own : Code p.d) (bits : Packet) : Frame p :=
  next c w ![unpack (bound p c) w.a.k own bits, own]

inductive Node (p : Params)
  | ready (w : Frame p)
  | running (w : Frame p) (bits : Packet)
  | sending (w : Frame p) (q : Code p.d) (bits : Packet)
  | waiting (w : Frame p) (q : Code p.d)
  | idle (w : Frame p)
  | tasked (w : Frame p) (bits : Packet)

open Node

def output : Node p → Point p
  | ready w | idle w => w.a.x
  | _ => 0

def react (c : Config) (i : Fin 2) (n : Node p) :
    Event (Data (Point p)) Packet → Node p
  | .wake => n
  | .computed S => match n with
    | running w bits => sending w (innovation c w i S) bits
    | _ => n
  | .received bits => match n with
    | waiting w q => ready (left c w q bits)
    | idle w => tasked w bits
    | _ => n

def act (c : Config) (i : Fin 2) (n : Node p) : Action (Request (Point p)) 2 × Node p :=
  match n with
  | ready w => if w.a.k < c.N then (.compute (request c w), running w [])
    else (.advance 0, n)
  | tasked w bits => (.compute (request c w), running w bits)
  | sending w q bits =>
    let msg := pack (bound p c) w.a.k q
    if i = 0 then (.communicate (1, msg), waiting w q)
    else (.communicate (0, msg), idle (right c w q bits))
  | _ => (.advance 0, n)

def protocol (p : Params) (c : Config) (T : Time) :
    Algorithm (Request (Point p)) (Data (Point p)) Packet (Point p) 2 where
  State := Node p
  root := 0
  clock _ := 0
  timer _ := T+1
  initial i _ := if i = 0 then ready (start p) else idle (start p)
  update i n _ e := react c i n e
  query i n _ := act c i n
  output := output

end

end LongTails.Algorithms.TimedErrorFeedback
