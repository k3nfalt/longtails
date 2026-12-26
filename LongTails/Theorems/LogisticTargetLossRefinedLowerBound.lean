import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Proofs.LogisticTargetCubic
import LongTails.Proofs.LogisticTargetExponential
import LongTails.Proofs.LogisticTargetLarge
import LongTails.Proofs.LogisticTargetLowerRates

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Proofs.SeparableLogisticSquare

namespace OracleTemplate.LogisticTargetLossRefinedLowerBound

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let n : ℝ := p.n
  let κ := (p.R / p.γ)^2
  let H := 1 / Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91 * L
  let Δ := Real.log 2 - p.ε
  let M := min n (Real.log (2 / p.ε) / p.ε)
  let X := κ * Real.log (2 + L / κ)
  let Y := min L (n * Real.log (2 + (κ + L) / n))
  let a₁ : ℝ := 1 / 2^43
  let a₂ : ℝ := 1 / 2^104
  let a₃ : ℝ := 1 / 2
  let a₄ : ℝ := 1 / (2^18000 * Real.exp (3 * 2^42))
  let a₅ : ℝ := 1 / 2^720
  let a₆ : ℝ := 1 / 2^104
  let a₇ : ℝ := 1 / 2400
  let a₈ : ℝ := a₅
  ⌈if H ≤ n then a₁ * (1 + κ * Δ * M)
   else if G ≤ n then
     if κ < G then Real.exp (a₂ * (Real.log n + X))
     else if κ < min (L^3) H then Real.exp (a₃ * L)
     else if κ < H then a₄ * κ * H
     else a₅ * κ * H
   else if κ ≤ n then Real.exp (a₆ * X)
   else if κ < H then Real.exp (a₇ * Y)
   else a₈ * κ * H⌉₊

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  apply LongTails.Proofs.SeparableLogisticDimension.lower (fun p => budget p (0 : Fin 1)) (fun _ => rfl)
  intro p hp η hη t ht
  simp only [budget, Nat.lt_ceil] at ht
  split at ht
  · exact practical hp hη t (low_round ht)
  rename_i coarse
  have fine := lt_of_not_ge coarse
  split at ht
  · rename_i hn
    split at ht
    · rename_i hk
      by_contra hit
      have ⟨two,rate⟩ := word_rate hp fine hη hit (min_eq_right (hk.le.trans hn)).symm hk.le
      exact ht.not_ge (exp_round two (by positivity) rate)
    rename_i hk
    split at ht
    · rename_i band
      apply middle_scale hp fine hn (le_of_not_gt hk) (lt_min_iff.mp band).1 hη t
      apply Nat.le_floor
      exact ht.le.trans_eq (congrArg Real.exp (by ring))
    rename_i band
    split at ht
    · rename_i room
      have cube : (Real.log (1/Real.sqrt p.ε))^3 ≤ (p.R/p.γ)^2 :=
        le_of_not_gt (fun h => band (lt_min h room))
      exact cubic_hard hp fine hn (max_le (le_of_not_gt hk) cube) room hη t (product_round ht)
    · rename_i room
      exact large_scale hp fine (le_of_not_gt room) hη t (product_round ht)
  · rename_i hn
    split at ht
    · rename_i hk
      by_contra hit
      have ⟨two,rate⟩ := word_rate hp fine hη hit (min_eq_right hk).symm (hk.trans (le_of_not_ge hn))
      have nn : 0 ≤ Real.log p.n := Real.log_nonneg (by exact_mod_cast p.n.pos)
      exact ht.not_ge (exp_round two (by positivity) ((le_add_of_nonneg_left nn).trans rate))
    rename_i hk
    split at ht
    · by_contra hit
      have ⟨two,rate⟩ := pair_rate hp fine hη hit (le_of_not_ge hk)
      exact ht.not_ge (exp_round two (by positivity) rate)
    · rename_i room
      exact large_scale hp fine (le_of_not_gt room) hη t (product_round ht)

end OracleTemplate.LogisticTargetLossRefinedLowerBound
