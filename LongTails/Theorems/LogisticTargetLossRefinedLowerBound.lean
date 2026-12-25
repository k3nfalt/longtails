import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Proofs.LogisticTargetCubic
import LongTails.Proofs.LogisticTargetExponential
import LongTails.Proofs.LogisticTargetLarge
import LongTails.Proofs.LogisticWordPairScale

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticSquare

namespace OracleTemplate.LogisticTargetLossRefinedLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91*L
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  let low := ⌊κ*Δ*M/2^42⌋₊
  let m := if 16*(p.n:ℝ)^2 ≤ κ then (p.n:ℕ)-1 else min ((p.n:ℕ)/2) ⌊κ/8⌋₊
  let r := ⌊L/(2000*(m:ℝ))⌋₊
  let word := if 2 ≤ r then r^(m-1) else 0
  let rank := max ⌊Real.exp (κ/2^99)/2⌋₊ (max low word)
  let middle := ⌊Real.exp (L/2)⌋₊
  let cubic := ⌊κ*H/(2^18000*Real.exp (3*2^42))⌋₊
  let large := ⌊κ*H/2^720⌋₊
  let d := (p.n:ℕ)/4
  let Y := min (κ/(p.n:ℝ)) (Real.exp (L/(1000*d)))
  let pairs := if 100 ≤ Y then ⌊Y/20⌋₊^d else 0
  let samples := max (max ⌊Real.exp ((p.n : ℝ)/2^99)/2⌋₊ (max low word)) pairs
  (if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then rank
    else if κ < min (L^3) H then middle
    else if κ < H then cubic
    else large
  else if κ ≤ (p.n : ℝ) then rank
  else if κ < H then samples
  else large) + 1

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  apply LongTails.Proofs.SeparableLogisticDimension.lower (fun p => budget p (0 : Fin 1)) (fun _ => rfl)
  intro p hp η hη t ht
  simp only [budget, Nat.lt_succ_iff] at ht
  by_cases coarse : 1/Real.sqrt p.ε ≤ (p.n : ℝ)
  · exact practical hp hη t (by simpa only [ite_eq_left coarse] using ht)
  have fine := lt_of_not_ge coarse
  by_cases hn : 2^91*Real.log (1/Real.sqrt p.ε) ≤ (p.n : ℝ)
  · by_cases hk : (p.R/p.γ)^2 < 2^91*Real.log (1/Real.sqrt p.ε)
    · apply LongTails.Proofs.LogisticWord.combined hp fine hη t _
        (LongTails.Proofs.LogisticWord.proportional_scale hp fine (hk.le.trans hn) le_rfl hk.le hη t)
      simpa only [ite_eq_right coarse, ite_eq_left hn, ite_eq_left hk] using ht
    by_cases band : (p.R/p.γ)^2 < min ((Real.log (1/Real.sqrt p.ε))^3) (1/Real.sqrt p.ε)
    · apply middle_scale hp fine hn (le_of_not_gt hk) (lt_min_iff.mp band).1 hη t
      simpa only [ite_eq_right coarse, ite_eq_left hn, ite_eq_right hk, ite_eq_left band] using ht
    by_cases room : (p.R/p.γ)^2 < 1/Real.sqrt p.ε
    · have cube : (Real.log (1/Real.sqrt p.ε))^3 ≤ (p.R/p.γ)^2 := le_of_not_gt (fun h => band (lt_min h room))
      apply cubic_hard hp fine hn (max_le (le_of_not_gt hk) cube) room hη t
      simpa only [ite_eq_right coarse, ite_eq_left hn, ite_eq_right hk, ite_eq_right band, ite_eq_left room] using ht
    · apply large_scale hp fine (le_of_not_gt room) hη t
      simpa only [ite_eq_right coarse, ite_eq_left hn, ite_eq_right hk, ite_eq_right band, ite_eq_right room] using ht
  · by_cases hk : (p.R/p.γ)^2 ≤ (p.n : ℝ)
    · apply LongTails.Proofs.LogisticWord.combined hp fine hη t _
        (LongTails.Proofs.LogisticWord.proportional_scale hp fine hk le_rfl (hk.trans (le_of_not_ge hn)) hη t)
      simpa only [ite_eq_right coarse, ite_eq_right hn, ite_eq_left hk] using ht
    by_cases room : (p.R/p.γ)^2 < 1/Real.sqrt p.ε
    · apply LongTails.Proofs.LogisticWord.extra hp fine hη t _
        (LongTails.Proofs.LogisticWord.combined hp fine hη t _
          (LongTails.Proofs.LogisticWord.proportional_scale hp fine le_rfl (le_of_not_ge hk) (le_of_not_ge hn) hη t))
      simpa only [ite_eq_right coarse, ite_eq_right hn, ite_eq_right hk, ite_eq_left room] using ht
    · apply large_scale hp fine (le_of_not_gt room) hη t
      simpa only [ite_eq_right coarse, ite_eq_right hn, ite_eq_right hk, ite_eq_right room] using ht

end OracleTemplate.LogisticTargetLossRefinedLowerBound
