import LongTails.Algorithms.SeparableLogisticFourContactRate
import LongTails.Algorithms.SeparableLogisticSingleHelperRate
import LongTails.Algorithms.SeparableLogisticUniformRates

namespace LongTails.Algorithms.SeparableLogisticFourContactChoice

open LongTails.Setups.SeparableLogisticLossGD

noncomputable def transition (p:Params) : ℕ :=
  let c:=(p.R/p.γ)^2
  let L:=Real.log (2/p.ε)
  let X:=L/Real.log (4/max p.ε (c-9))
  ⌈2^54*(L+X^2)⌉₊

noncomputable def below (p:Params) : ℕ := ⌈2^44*Real.log (2/p.ε)/(9-(p.R/p.γ)^2)⌉₊

noncomputable def limit (p:Params) : ℕ :=
  if (p.R/p.γ)^2<9 then min (below p) (transition p) else transition p

noncomputable def rate (p:Params) : ℝ :=
  let c:=(p.R/p.γ)^2
  if c<9 ∧ below p≤transition p then SeparableLogisticSingleHelperRate.rate p
  else if c≤9+1/2^32 then SeparableLogisticFourContactRate.rate p else SeparableLogisticUniformRates.finiteRate p

end LongTails.Algorithms.SeparableLogisticFourContactChoice
