import LongTails.Template
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sigmoid
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

open MeasureTheory OracleTemplate
open scoped RealInnerProductSpace

namespace LongTails.Setups.TunedSeparatorGDHighProbability

structure Params where
  n : ℕ+
  d : ℕ+
  γ : ℝ
  R : ℝ
  δ : ℝ

abbrev Point (p : Params) := EuclideanSpace ℝ (Fin p.d)

def Data (p : Params) := Fin p.n → Point p

noncomputable def radius {p : Params} (z : Data p) : ℝ :=
  ⨆ i, ‖z i‖

noncomputable def margin {p : Params} (z : Data p) : ℝ :=
  ⨆ u : {u : Point p // ‖u‖ = 1}, ⨅ i, ⟪u.val, z i⟫

def Instance (p : Params) := {z : Data p // margin z = p.γ ∧ radius z = p.R}

def Separates {p : Params} (z : Data p) (w : Point p) : Prop :=
  ∀ i, 0 < ⟪w, z i⟫

noncomputable def gradient {p : Params} (z : Data p) (w : Point p) : Point p :=
  -((p.n : ℝ)⁻¹ • ∑ i, Real.sigmoid (-⟪w, z i⟫) • z i)

noncomputable def answer {p : Params} (z : Data p) (w : Point p) : Point p × Bool := by
  classical
  exact (gradient z w, decide (Separates z w))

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
  valid p := 4 ≤ (p.d : ℕ) ∧ 25 ≤ (p.n : ℕ) ∧ 0 < p.γ ∧ 8*p.γ ≤ p.R ∧ 0 < p.δ ∧ p.δ < 1/1024
  admissible _ z O :=
    ∀ history q seed, O.answer history q seed = answer z.val q.2
  allowedAlgorithm p A := ∃ P, A = gd p P
  successful p z out P := (P : Measure _) {ω | ¬ Separates z.val (out ω)} < ENNReal.ofReal p.δ

end LongTails.Setups.TunedSeparatorGDHighProbability
