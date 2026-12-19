import LongTails.Template
import Mathlib.Data.Nat.Size
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

namespace LongTails.Setups.EnvelopeSaddle

open Classical OracleTemplate MeasureTheory
open scoped RealInnerProductSpace

structure Public where
  d : ℕ
  ε : ℝ
  δ : ℝ

structure Profile extends Public where
  ℓ : ℝ → ℝ
  η : ℝ

structure Params extends Profile where
  B : ℕ
  K : ℕ

structure Bounds extends Profile where
  Δ : ℝ

noncomputable def instanceBounds (p : Params) (Δ c : ℝ) : Bounds :=
  ⟨⟨p.toPublic, fun s => c * p.ℓ s, p.η⟩, Δ⟩

abbrev Point (p : Public) := EuclideanSpace ℝ (Fin p.d)
abbrev Reply (p : Public) := ℝ × Point p × (Point p →L[ℝ] Point p)

structure Shape (p : Profile) : Prop where
  grad : 0 < p.ε
  curv : 0 < p.δ
  risk : 0 < p.η
  half : p.η ≤ 1 / 2
  nonneg : 0 ≤ p.ℓ 0
  pos : ∀ s, 0 < s → 0 < p.ℓ s
  mono : MonotoneOn p.ℓ (Set.Ici 0)
  ratio : ∀ s r, 0 < s → s ≤ r → s * p.ℓ r ≤ r * p.ℓ s

structure Regular (p : Bounds) : Prop extends Shape p.toProfile where
  gap : 0 < p.Δ

def certified (p : Public) (g : Point p) (H : Point p →L[ℝ] Point p) : Prop :=
  ‖g‖ ≤ p.ε ∧ ∀ v, -p.δ * ‖v‖ ^ 2 ≤ ⟪v, H v⟫

def stationary (p : Public) (f : Point p → ℝ) (x : Point p) : Prop :=
  certified p (gradient f x) (fderiv ℝ (gradient f) x)

def legal (p : Bounds) (f : Point p.toPublic → ℝ) (O : Oracle (Point p.toPublic) (Reply p.toPublic)) : Prop :=
  ContDiff ℝ 3 f ∧
  (∀ x, ‖fderiv ℝ (fderiv ℝ (gradient f)) x‖ ≤ p.ℓ ‖gradient f x‖) ∧
  (∀ x, f 0 - f x ≤ p.Δ) ∧
  (∀ history q seed, O.answer history (0, q) seed =
    (f q, gradient f q, fderiv ℝ (gradient f) q))

def success (p : Profile) (f : Point p.toPublic → ℝ) {Ω : Type} [MeasurableSpace Ω]
    (output : Ω → Point p.toPublic) (P : ProbabilityMeasure Ω) : Prop :=
  MeasurableSet {ω | stationary p.toPublic f (output ω)} ∧
    (1 - p.η) ≤ (P : Measure _).real {ω | stationary p.toPublic f (output ω)}

def band (p : Params) (Δ : ℝ) : Prop :=
  p.ε ^ 2 / p.δ / 2 ^ p.K ≤ Δ ∧ Δ ≤ p.ε ^ 2 / p.δ * 2 ^ p.K

noncomputable def complexity (q : Bounds) : ℝ :=
  let u := if h : ∃ s : ℝ, 0 < s ∧ s * q.ℓ s = q.δ ^ 2 then h.choose else 0
  let t := min q.ε u
  q.Δ * Real.sqrt (q.ℓ t / t ^ 3)

noncomputable abbrev spec : Setup where
  Params := Params
  Public := Public
  Instance p := Point p → ℝ
  Query := Point
  Reply := Reply
  Output := Point
  publicInput := fun p => p.toPublic
  valid p := Shape p.toProfile ∧ 2 ^ 34 ≤ p.B ∧ 0 < p.d ∧
    (4 * p.B ^ 4 ≤ p.d ∨ p.B ≤ Nat.size p.K)
  admissible p f O := ∃ Δ c : ℝ, band p Δ ∧ 0 < c ∧
    complexity (instanceBounds p Δ c) ≤ p.B ∧ legal (instanceBounds p Δ c) f O
  successful p f := success p.toProfile f

end LongTails.Setups.EnvelopeSaddle
