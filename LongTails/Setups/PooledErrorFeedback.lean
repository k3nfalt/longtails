import LongTails.Setups.SmoothAndConvex
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory OracleTemplate

namespace LongTails.Setups.PooledErrorFeedback

structure Params where
  d : ℕ
  L : ℝ
  R : ℝ
  D : ℝ
  ε : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

def valid (p : Params) : Prop :=
  0 < p.L ∧ 0 < p.R ∧ 0 ≤ p.D ∧ 0 < p.ε

def smooth (p : Params) (f : Point p → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ (∀ x, HasGradientAt f (gradient f x) x) ∧
    (∀ x y, ‖gradient f x - gradient f y‖ ≤ p.L * ‖x - y‖) ∧
    ∃ u, IsMinOn f Set.univ u ∧ ‖u‖ ≤ p.R

noncomputable def energy {E : Type} [NormedAddCommGroup E] (r : List E → E) :
    List E → ℝ
  | [] => 0
  | x :: xs => energy r xs + ‖r (x :: xs)‖ ^ 2

noncomputable def device {E : Type} [NormedAddCommGroup E] (g : E → E)
    (r : List E → E) : Oracle E E where
  answer h q _ :=
    let xs := (h.map (fun t => t.1.2)).reverse
    g q.2 + r xs - r (q.2 :: xs)

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  Instance p := Point p → ℝ
  Query := Point
  Reply := Point
  Output := Point
  publicInput := id
  valid := valid
  admissible p f o := smooth p f ∧ ∃ r : List (Point p) → Point p,
    r [] = 0 ∧ (∀ h, energy r h ≤ (h.length : ℝ) * p.D ^ 2) ∧ o = device (gradient f) r
  successful p f output P := ∃ u, IsMinOn f Set.univ u ∧
    (∀ ω, f (output ω) - f u ≤ p.ε) ∧
    Integrable (fun ω => f (output ω) - f u) (P : Measure _) ∧
    (∫ ω, f (output ω) - f u ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.PooledErrorFeedback
