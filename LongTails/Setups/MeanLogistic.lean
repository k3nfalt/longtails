import Mathlib.MeasureTheory.Integral.Bochner.Basic
import LongTails.Setups.SeparableLogisticLossGD
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.MeanLogistic

structure Params extends SeparableLogisticLossGD.Params where
  d : ℕ+
  δ : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)
abbrev Rows (p : Params) := Fin p.n → Point p

noncomputable def margin {p : Params} (x : Rows p) : ℝ :=
  ⨆ u : {u : Point p // ‖u‖ = 1}, ⨅ i, ⟪u.val, x i⟫

def Instance (p : Params) :=
  {x : Rows p // margin x = p.γ ∧ (⨆ i, ‖x i‖) = p.R}

noncomputable def loss {p : Params} (x : Rows p) (w : Point p) : ℝ :=
  (∑ i, Real.log (1 + Real.exp (-⟪w, x i⟫))) / (p.n : ℝ)

noncomputable def gradient {p : Params} (x : Rows p) (w : Point p) : Point p :=
  -((p.n : ℝ)⁻¹ • ∑ i, Real.sigmoid (-⟪w, x i⟫) • x i)

noncomputable def answer {p : Params} (x : Rows p) (w : Point p) : Point p × Bool := by
  classical
  exact (gradient x w, decide (loss x w ≤ p.ε))

abbrev Seed (p : Params) := Set.Ioi (0 : ℝ) × Point p

noncomputable def gd (p : Params) (P : ProbabilityMeasure (Seed p)) :
    Algorithm (Point p) (Point p × Bool) (Point p) where
  Seed := Seed p
  law := P
  State := Seed p
  initial := id
  query s := (0, s.2)
  update s r := (s.1, if r.2 then s.2 else s.2 - s.1.val • r.1)
  output := Prod.snd

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  publicInput := id
  Instance := Instance
  Query := Point
  Reply p := Point p × Bool
  Output := Point
  valid p := SeparableLogisticLossGD.spec.valid p.toParams ∧ (p.n : ℕ) ≤ p.d ∧
    0 < p.δ ∧ p.δ < 1/1024
  admissible _ x O := ∀ history q seed, O.answer history q seed = answer x.val q.2
  allowedAlgorithm p A := ∃ P, A = gd p P
  successful p x out P :=
    Integrable (fun ω => loss x.val (out ω)) (P : Measure _) ∧
    (∫ ω, loss x.val (out ω) ∂(P : Measure _)) ≤ p.ε

end LongTails.Setups.MeanLogistic
