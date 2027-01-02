import LongTails.TemplateLowerBound
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory OracleTemplate

noncomputable section

namespace LongTails.Setups.RandomizedGdSchedule

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

structure Params where
  ε : ℝ

structure Problem where
  d : ℕ
  L : ℝ
  f : Space d → ℝ
  x0 : Space d
  xstar : Space d

def Problem.Valid (p : Problem) : Prop :=
  0 < p.L ∧ ConvexOn ℝ Set.univ p.f ∧ Differentiable ℝ p.f ∧
  (∀ x y, ‖gradient p.f x - gradient p.f y‖ ≤ p.L * ‖x - y‖) ∧
  IsMinOn p.f Set.univ p.xstar

abbrev Displacement := ℕ → ℝ

def Problem.point (p : Problem) (z : Displacement) : Space p.d :=
  p.x0 + WithLp.toLp 2 (fun i : Fin p.d => z i.val)

structure Reply where
  L : ℝ
  value : ℝ
  grad : Displacement

def Problem.reply (p : Problem) (z : Displacement) : Reply :=
  let x := p.point z
  let g := gradient p.f x
  ⟨p.L, p.f x, fun j => if hj : j < p.d then g ⟨j, hj⟩ else 0⟩

abbrev Schedule := ℕ → ℝ

structure State where
  h : Schedule
  k : ℕ
  z : Displacement

def descent (law : ProbabilityMeasure Schedule) : Algorithm Displacement Reply Displacement where
  Seed := Schedule
  law := law
  State := State
  initial h := ⟨h, 0, 0⟩
  query s := (0, s.z)
  update s r := ⟨s.h, s.k + 1, s.z - (s.h s.k / r.L) • r.grad⟩
  output s := s.z

def Problem.gap (p : Problem) (z : Displacement) : ℝ :=
  p.f (p.point z) - p.f p.xstar

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance _ := Problem
  Query _ := Displacement
  Reply _ := Reply
  Output _ := Displacement
  publicInput := id
  valid q := 0 < q.ε
  allowedAlgorithm _ A := ∃ law : ProbabilityMeasure Schedule, A = descent law
  admissible _ p O :=
    p.Valid ∧ ∀ history z seed, O.answer history (0, z) seed = p.reply z
  successful q p out P :=
    Integrable (fun ω => p.gap (out ω)) (P : Measure _) ∧
    (∫ ω, p.gap (out ω) ∂(P : Measure _)) ≤ q.ε * (p.L / 2) * ‖p.x0 - p.xstar‖ ^ 2

end LongTails.Setups.RandomizedGdSchedule
