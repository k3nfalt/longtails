import LongTails.Setups.SeparableLogisticLossGD

open MeasureTheory OracleTemplate

namespace LongTails.Setups.EmpiricalLogisticExcessGD

open SeparableLogisticLossGD

noncomputable def optimum {p : SeparableLogisticLossGD.Params} (D : Data p) : ℝ :=
  ⨅ w, loss D w

noncomputable def excess {p : SeparableLogisticLossGD.Params} (D : Data p) (w : Point p) : ℝ :=
  loss D w - optimum D

def regime (p : SeparableLogisticLossGD.Params) : Prop :=
  let H := 1 / Real.sqrt p.ε
  let L := 1 + Real.log H
  0 < p.ε ∧ p.ε < Real.log 2 ∧ 0 ≤ p.γ ∧ 128 * L ≤ p.n ∧
    (p.γ = 0 ∨ 2 ^ 76 * L ^ 3 ≤ (p.R / p.γ) ^ 2)

def belowThreshold (p : SeparableLogisticLossGD.Params) : Prop :=
  p.γ = 0 ∧ 0 < p.R ∧ p.ε < (1 - 1 / (p.n : ℝ)) * Real.log 2

def finiteRegime (p : SeparableLogisticLossGD.Params) : Prop :=
  0 < p.γ ∨ p.R = 0 ∨ (1 - 1 / (p.n : ℝ)) * Real.log 2 ≤ p.ε

noncomputable def spec : Setup := { SeparableLogisticLossGD.spec with
  valid := fun p => regime p ∧ finiteRegime p ∧ Nonempty (Instance p)
  successful := fun p D out P => ∀ᵐ ω ∂(P : Measure _), excess D.val (out ω) ≤ p.ε
}

end LongTails.Setups.EmpiricalLogisticExcessGD
