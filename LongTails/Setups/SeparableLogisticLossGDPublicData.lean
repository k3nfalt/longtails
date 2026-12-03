import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.SeparableLogisticLossGDPublicData

structure Params where
  n : ℕ+
  ε : ℝ
  x : Fin n → EuclideanSpace ℝ (Fin n)
  positive : Fin n → Bool

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.n)

noncomputable def signed (p : Params) (i : Fin p.n) : Point p :=
  if p.positive i then p.x i else -p.x i

noncomputable def radius (p : Params) : ℝ :=
  ⨆ i, ‖p.x i‖

noncomputable def margin (p : Params) : ℝ :=
  ⨆ u : {u : Point p // ‖u‖ = 1}, ⨅ i, ⟪u.val, signed p i⟫

noncomputable def loss (p : Params) (w : Point p) : ℝ :=
  (∑ i, Real.log (1 + Real.exp (-⟪w, signed p i⟫))) / (p.n : ℝ)

noncomputable def gradient (p : Params) (w : Point p) : Point p :=
  -((p.n : ℝ)⁻¹ • ∑ i, Real.sigmoid (-⟪w, signed p i⟫) • signed p i)

noncomputable def answer (p : Params) (w : Point p) : Point p × Bool := by
  classical
  exact (gradient p w, decide (loss p w ≤ p.ε))

noncomputable def gd (p : Params) (η : ℝ) : Algorithm (Point p) (Point p × Bool) (Point p) where
  State := Point p
  initial := fun _ => 0
  query := fun w => (0, w)
  update := fun w r => if r.2 then w else w - η • r.1
  output := id

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  publicInput := id
  Instance _ := Unit
  Query := Point
  Reply p := Point p × Bool
  Output := Point
  valid p := 512 ≤ p.n.val ∧ 0 < margin p ∧ 10 * margin p ≤ 7 * radius p ∧
    1 / (p.n : ℝ) ^ 2 ≤ p.ε ∧ p.ε ≤ 1 / 512
  admissible p _ O := ∀ history q seed, O.answer history q seed = answer p q.2
  allowedAlgorithm p A := ∃ η : ℝ, 0 < η ∧ A = gd p η
  successful p _ out P := ∀ᵐ ω ∂(P : Measure _), loss p (out ω) ≤ p.ε

end LongTails.Setups.SeparableLogisticLossGDPublicData
