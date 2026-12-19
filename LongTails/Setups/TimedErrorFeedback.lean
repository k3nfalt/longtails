import LongTails.TemplateDistributed
import LongTails.Setups.SmoothAndConvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace LongTails.Setups.TimedErrorFeedback

open DistributedTemplate MeasureTheory

structure Params where
  d : ℕ
  L : ℝ
  R : ℝ
  D : ℝ
  ε : ℝ
  h : Time
  b : Time

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Point (p : Params) := Vec p.d
abbrev Duo (E : Type) := Fin 2 → E
abbrev Sites (p : Params) := Duo (Point p → ℝ)
abbrev Residual (p : Params) := Duo (List (Point p) → Point p)
abbrev Data (E : Type) := ℕ → E
abbrev Request (E : Type) := E × ℕ
abbrev Packet := List Bool
abbrev Link := Option (Time × Fin 2 × Packet)

noncomputable section

def energy {E : Type} [NormedAddCommGroup E] (r : List E → E) : List E → ℝ
  | [] => 0
  | x :: xs => energy r xs + ‖r (x :: xs)‖ ^ 2

def total {E : Type} [AddCommGroup E] (g : E → E) (xs : List E) := (xs.map g).sum

def extend {E : Type} (xs : List E) (x : E) (n : ℕ) := List.replicate n x ++ xs

def readings {E : Type} [AddCommGroup E] (g : E → E) (r : List E → E) (xs : List E)
    (q : Request E) : Data E := fun j =>
  if j < q.2 then
    let h := extend xs q.1 (j+1)
    total g h - r h
  else 0

structure Local (E : Type) where
  hist : List E
  pending : Option (Time × Request E)

def engine (p : Params) (g : Duo (Point p → Point p)) (r : Residual p) :
    ComputationOracle (Request (Point p)) (Data (Point p)) Unit 2 where
  State := Local (Point p)
  initial _ _ := ⟨[],none⟩
  submit _ s t q :=
    if s.pending.isSome then s else ⟨s.hist, some (t + q.2 * p.h, q)⟩
  answer i s t := match s.pending with
    | none => none
    | some (finish,q) =>
      if finish ≤ t then
        some (readings (g i) (r i) s.hist q, ⟨extend s.hist q.1 q.2,none⟩)
      else none

def channel (b : Time) : CommunicationOracle Packet Unit 2 where
  State := Link
  initial _ := none
  submit s t i q :=
    if s.isSome || i == q.1 then s else some (t + q.2.length * b, q.1, q.2)
  answer s t := match s with
    | none => none
    | some (finish,j,x) => if finish ≤ t then some ((j,x),none) else none

def system (p : Params) (g : Duo (Point p → Point p)) (r : Residual p) :
    Oracle (Request (Point p)) (Data (Point p)) Packet 2 where
  computation := engine p g r
  communication := channel p.b

def obj {p : Params} (f : Sites p) : Point p → ℝ := f 0 + f 1

def valid (p : Params) := 0 < p.L ∧ 0 < p.R ∧ 0 ≤ p.D ∧ 0 < p.ε ∧ 0 < p.h ∧ 0 < p.b

def spec : Setup where
  Params := Params
  Public := Params
  numWorkers _ := 2
  Instance := Sites
  ComputeQuery p := Request (Point p)
  ComputeReply p := Data (Point p)
  CommReply _ := Packet
  Output := Point
  publicInput := id
  valid := valid
  admissible p f O :=
    (∀ i, ConvexOn ℝ Set.univ (f i) ∧ ∀ x, HasGradientAt (f i) (gradient (f i) x) x) ∧
    (∀ x y, ‖gradient (obj f) x - gradient (obj f) y‖ ≤ p.L * ‖x - y‖) ∧
    (∃ u, IsMinOn (obj f) Set.univ u ∧ ‖u‖ ≤ p.R) ∧
    ∃ r : Residual p, (∀ i, r i [] = 0 ∧
      ∀ xs, energy (r i) xs ≤ (xs.length : ℝ) * p.D ^ 2) ∧
      O = system p (fun i => gradient (f i)) r
  successful p f out P := ∃ u, IsMinOn (obj f) Set.univ u ∧
    (∀ ω, obj f (out ω) - obj f u ≤ p.ε) ∧
    Integrable (fun ω => obj f (out ω) - obj f u) (P : Measure _) ∧
    (∫ ω, obj f (out ω) - obj f u ∂(P : Measure _)) ≤ p.ε

end

end LongTails.Setups.TimedErrorFeedback
