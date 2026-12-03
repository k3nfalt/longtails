import LongTails.Setups.SeparableLogisticLossGD

open OracleTemplate
open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Setups.SeparableLogisticLossGDBelowInitial

noncomputable def spec : Setup := { SeparableLogisticLossGD.spec with
  valid := fun p => SeparableLogisticLossGD.spec.valid p ∧ p.ε < Real.log 2 }

end LongTails.Setups.SeparableLogisticLossGDBelowInitial
