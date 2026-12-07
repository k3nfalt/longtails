import LongTails.Setups.EmpiricalLogisticExcessGD

open MeasureTheory OracleTemplate

namespace LongTails.Setups.EmpiricalLogisticExcessGDLower

open SeparableLogisticLossGD
open EmpiricalLogisticExcessGD (optimum excess belowThreshold regime)

abbrev Rows (p : Params) := Fin p.n → Point p

def dataset {p : Params} (z : Rows p) : Data p := ⟨z, fun _ => true⟩

noncomputable def logistic (s : ℝ) : ℝ := Real.log (1 + Real.exp (-s))

noncomputable def risk {p : Params} (s : Fin p.n → ℝ) : ℝ :=
  (∑ i, logistic (s i)) / (p.n : ℝ)

def Certificate {p : Params} (z : Rows p) (a : Fin p.n → ℝ) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ ∑ i, a i • z i = 0

def Compatible {p : Params} (z : Rows p) (s : Fin p.n → ℝ) : Prop :=
  ∃ a, Certificate z a ∧ ∑ i, a i * s i ≤ 0

noncomputable def envelope {p : Params} (z : Rows p) : ℝ :=
  sInf (risk (p := p) '' {s | Compatible z s})

structure Params extends SeparableLogisticLossGD.Params where
  calls : ℕ
  window : Option (Rows toParams × ℝ) := none

noncomputable def challenge (p : Params) : Prop := match p.window with
  | none => 0 < p.γ ∨ belowThreshold p.toParams
  | some (z, r) => p.γ = 0 ∧ 0 < p.R ∧ 0 < r ∧ radius (dataset z) = p.R ∧
      margin (dataset z) = 0 ∧ p.ε < optimum (dataset z) - envelope z

noncomputable def nearby (p : Params) (D : Instance p.toParams) : Prop := match p.window with
  | none => True
  | some (z, r) => dist (signed D.val) z < r

noncomputable def spec : Setup where
  Params := Params
  Public := SeparableLogisticLossGD.Params
  publicInput := Params.toParams
  Instance := Instance
  Query := Point
  Reply p := Point p × Bool
  Output := Point
  valid p := regime p.toParams ∧ challenge p ∧ Nonempty (Instance p.toParams)
  admissible p D O := SeparableLogisticLossGD.spec.admissible p.toParams D O ∧ nearby p D
  allowedAlgorithm := SeparableLogisticLossGD.spec.allowedAlgorithm
  successful p D out P := ∀ᵐ ω ∂(P : Measure _), excess D.val (out ω) ≤ p.ε

end LongTails.Setups.EmpiricalLogisticExcessGDLower
