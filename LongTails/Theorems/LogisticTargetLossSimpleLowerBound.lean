import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Proofs.LogisticNeighborLarge
import LongTails.Proofs.LogisticNeighborRates

open LongTails.Proofs.LogisticTargetLoss (lower)
open LongTails.Proofs
open LongTails.Proofs.SeparableLogisticSquare

namespace OracleTemplate.LogisticTargetLossSimpleLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91*L
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  let low := ⌊κ*Δ*M/2^42⌋₊
  let rank := ⌊Real.exp (κ/2^99)/2⌋₊
  let middle := ⌊Real.exp (L/2)⌋₊
  let cubic := ⌊κ*H/(2^64*Real.exp 500*Real.sqrt L)⌋₊
  let large := ⌊κ*H/2^720⌋₊
  let samples := ⌊Real.exp ((p.n : ℝ)/2^99)/2⌋₊
  if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then rank
    else if κ < min (L^3) H then middle
    else if κ < H then cubic
    else large
  else if κ ≤ (p.n : ℝ) then rank
  else if κ < H then samples
  else large

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  apply LongTails.Proofs.SeparableLogisticDimension.lower (fun p => budget p (0 : Fin 1)) (fun _ => rfl)
  intro p hp η hη t ht
  by_cases coarse : 1/Real.sqrt p.ε ≤ (p.n : ℝ)
  · exact LogisticNeighbor.rare hp hη t (by simpa only [budget, ite_eq_left coarse] using ht)
  have fine := lt_of_not_ge coarse
  by_cases hn : 2^91*Real.log (1/Real.sqrt p.ε) ≤ (p.n : ℝ)
  · by_cases hk : (p.R/p.γ)^2 < 2^91*Real.log (1/Real.sqrt p.ε)
    · apply LogisticNeighbor.proportional hp fine (hk.le.trans hn) le_rfl hk.le hη t
      simpa only [budget, ite_eq_right coarse, ite_eq_left hn, ite_eq_left hk] using ht
    by_cases band : (p.R/p.γ)^2 < min ((Real.log (1/Real.sqrt p.ε))^3) (1/Real.sqrt p.ε)
    · apply LogisticNeighbor.middle hp fine hn (le_of_not_gt hk) (lt_min_iff.mp band).1 hη t
      simpa only [budget, ite_eq_right coarse, ite_eq_left hn, ite_eq_right hk, ite_eq_left band] using ht
    by_cases room : (p.R/p.γ)^2 < 1/Real.sqrt p.ε
    · have cube : (Real.log (1/Real.sqrt p.ε))^3 ≤ (p.R/p.γ)^2 := le_of_not_gt (fun h => band (lt_min h room))
      apply LogisticNeighbor.cubic hp fine hn (max_le (le_of_not_gt hk) cube) room hη t
      simpa only [budget, ite_eq_right coarse, ite_eq_left hn, ite_eq_right hk, ite_eq_right band, ite_eq_left room] using ht
    · apply LogisticNeighbor.large_scale hp fine (le_of_not_gt room) hη t
      simpa only [budget, ite_eq_right coarse, ite_eq_left hn, ite_eq_right hk, ite_eq_right band, ite_eq_right room] using ht
  · by_cases hk : (p.R/p.γ)^2 ≤ (p.n : ℝ)
    · apply LogisticNeighbor.proportional hp fine hk le_rfl (hk.trans (le_of_not_ge hn)) hη t
      simpa only [budget, ite_eq_right coarse, ite_eq_right hn, ite_eq_left hk] using ht
    by_cases room : (p.R/p.γ)^2 < 1/Real.sqrt p.ε
    · apply LogisticNeighbor.proportional hp fine le_rfl
        (le_of_not_ge hk) (le_of_not_ge hn) hη t
      simpa only [budget, ite_eq_right coarse, ite_eq_right hn, ite_eq_right hk, ite_eq_left room] using ht
    · apply LogisticNeighbor.large_scale hp fine (le_of_not_gt room) hη t
      simpa only [budget, ite_eq_right coarse, ite_eq_right hn, ite_eq_right hk, ite_eq_right room] using ht

end OracleTemplate.LogisticTargetLossSimpleLowerBound
