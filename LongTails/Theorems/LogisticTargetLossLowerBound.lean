import LongTails.Setups.LogisticTargetLoss
import LongTails.Proofs.LogisticTargetCubic
import LongTails.Proofs.LogisticTargetExponential
import LongTails.Proofs.LogisticTargetLarge

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Setups.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetLossLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetLoss.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91*L
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  let low := ⌊κ*Δ*M/2^42⌋₊
  let rank := ⌊Real.exp (κ/2^94)/2^18000⌋₊
  let middle := ⌊Real.exp (L/2)/2^18000⌋₊
  let cubic := ⌊κ*H/(2^18000*Real.exp (3*2^42))⌋₊
  let large := ⌊κ*H/Real.exp (10^34)⌋₊
  let samples := ⌊Real.exp ((p.n : ℝ)/2^94)/2^18000⌋₊
  if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then rank
    else if κ < min (L^3) H then middle
    else if κ < H then cubic
    else large
  else if κ ≤ (p.n : ℝ) then rank
  else if κ < H then samples
  else large

theorem result : NonConvergence LongTails.Setups.LogisticTargetLoss.spec budget := by
  apply lower (fun p => budget p (0 : Fin 1))
  intro row p hp η hη t ht
  simp only [budget, table_cases p, regime_eq hp.2.2.2] at ht
  cases row with
  | low => exact practical hp hη t ht
  | rank => exact rank_hard (Or.inl rfl) hp hη t ht
  | fewRank => exact rank_hard (Or.inr rfl) hp hη t ht
  | fewSamples => exact few_samples_hard hp hη t ht
  | middle => exact middle_hard hp hη t ht
  | cubic => exact cubic_hard hp hη t ht
  | large | fewLarge => exact large_hard hp hp.2.2.2.1 hp.2.2.2.2.2 hη t ht

end OracleTemplate.LogisticTargetLossLowerBound
