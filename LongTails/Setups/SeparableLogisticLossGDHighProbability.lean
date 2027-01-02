import LongTails.Setups.SeparableLogisticLossGDExpectation

open MeasureTheory OracleTemplate

namespace LongTails.Setups.SeparableLogisticLossGDHighProbability

structure Params extends SeparableLogisticLossGDExpectation.Params where
  δ : ℝ

noncomputable def spec : Setup where
  Params := Params
  Public := Params
  publicInput := id
  Instance p := SeparableLogisticLossGDExpectation.Instance p.toParams
  Query p := SeparableLogisticLossGDExpectation.Point p.toParams
  Reply p := SeparableLogisticLossGDExpectation.Point p.toParams × Bool
  Output p := SeparableLogisticLossGDExpectation.Point p.toParams
  valid p := SeparableLogisticLossGDExpectation.spec.valid p.toParams ∧ 0 < p.δ ∧ p.δ < 1/1024
  admissible p := SeparableLogisticLossGDExpectation.spec.admissible p.toParams
  allowedAlgorithm p := SeparableLogisticLossGDExpectation.spec.allowedAlgorithm p.toParams
  successful p x out P :=
    (P : Measure _) {ω | p.ε < SeparableLogisticLossGDExpectation.loss x.val (out ω)} < ENNReal.ofReal p.δ

end LongTails.Setups.SeparableLogisticLossGDHighProbability
