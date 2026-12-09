import LongTails.Setups.SeparableLogisticLossGD

open LongTails.Setups.SeparableLogisticLossGD

namespace LongTails.Setups.LogisticTargetLoss

inductive Regime
  | low | rank | middle | cubic | large | fewRank | fewSamples | fewLarge

def threshold : ℝ := 2^91

noncomputable def inRegime (row : Regime) (p : Params) : Prop :=
  let n : ℝ := p.n
  let κ := (p.R / p.γ)^2
  let H := 1 / Real.sqrt p.ε
  let L := Real.log H
  match row with
  | .low => H ≤ n
  | .rank => n < H ∧ threshold * L ≤ n ∧ κ < threshold * L
  | .middle => n < H ∧ threshold * L ≤ n ∧ threshold * L ≤ κ ∧ κ < min (L^3) H
  | .cubic => n < H ∧ threshold * L ≤ n ∧ max (threshold * L) (L^3) ≤ κ ∧ κ < H
  | .large => n < H ∧ threshold * L ≤ n ∧ H ≤ κ
  | .fewRank => n < H ∧ n < threshold * L ∧ κ ≤ n
  | .fewSamples => n < H ∧ n < threshold * L ∧ n < κ ∧ κ < H
  | .fewLarge => n < H ∧ n < threshold * L ∧ H ≤ κ

noncomputable def regime (p : Params) : Regime :=
  let n : ℝ := p.n
  let κ := (p.R / p.γ)^2
  let H := 1 / Real.sqrt p.ε
  let L := Real.log H
  if H ≤ n then .low
  else if threshold * L ≤ n then
    if κ < threshold * L then .rank
    else if κ < min (L^3) H then .middle
    else if κ < H then .cubic else .large
  else if κ ≤ n then .fewRank
  else if κ < H then .fewSamples else .fewLarge

noncomputable def spec : OracleTemplate.Setup :=
  { SeparableLogisticLossGD.spec with
    valid := fun p => SeparableLogisticLossGD.spec.valid p ∧
      5 ≤ (p.n : ℕ) ∧ 64 ≤ (p.R / p.γ)^2 }

noncomputable def rowSpec (row : Regime) : OracleTemplate.Setup :=
  { SeparableLogisticLossGD.spec with
    valid := fun p => SeparableLogisticLossGD.spec.valid p ∧
      5 ≤ (p.n : ℕ) ∧ 64 ≤ (p.R / p.γ)^2 ∧ inRegime row p }

end LongTails.Setups.LogisticTargetLoss
