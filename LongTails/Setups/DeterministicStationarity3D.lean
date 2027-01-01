import LongTails.TemplateLowerBound
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

namespace LongTails.Setups.DeterministicStationarity3D

open OracleTemplate

abbrev Point := EuclideanSpace ℝ (Fin 3)

structure Params where
  ε : ℝ
  x0 : Point

def Admissible (x0 : Point) (f : Point → ℝ) : Prop :=
  Differentiable ℝ f ∧
  (∀ x y, ‖gradient f x - gradient f y‖ ≤ ‖x - y‖) ∧
  ∀ x, f x0 - f x ≤ 1

abbrev spec : Setup where
  Params := Params
  Public := Params
  Instance _ := Point → ℝ
  Query _ := Point
  Reply _ := ℝ × Point
  Output _ := Point
  publicInput := id
  valid p := 0 < p.ε
  allowedAlgorithm _ A := ∀ s t, A.initial s = A.initial t
  admissible p f oracle :=
    Admissible p.x0 f ∧
    ∀ history x seed, oracle.answer history (0, x) seed = (f x, gradient f x)
  successful p f output _ := ∀ ω, ‖gradient f (output ω)‖ ≤ p.ε

end LongTails.Setups.DeterministicStationarity3D
