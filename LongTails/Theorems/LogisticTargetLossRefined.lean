import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Proofs.LogisticTargetUpperRates

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Proofs.LogisticTargetMisses
open LongTails.Proofs.SeparableLogisticSquare

namespace OracleTemplate.LogisticTargetLossRefined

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
  let a₁ : ℝ := 2^17
  let a₂ : ℝ := 8
  let a₃ : ℝ := 2
  let a₄ : ℝ := 2144
  let a₅ : ℝ := 2144
  let a₆ : ℝ := 16
  let a₇ : ℝ := 32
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

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  let η (p : Params) : ℝ :=
    let κ := (p.R / p.γ)^2
    let H := 1 / Real.sqrt p.ε
    let G := 2^91 * Real.log H
    let ranked := chooseRate (rankCount p) (sampleCount p) (rankStep p) (sampleRate p)
    if H ≤ (p.n : ℝ) then LongTails.Algorithms.LogisticTargetLoss.lowStep p
    else if G ≤ (p.n : ℝ) then
      if κ < G then ranked else H/p.R^2
    else if κ ≤ (p.n : ℝ) then ranked
    else if κ < H then bestStep p
    else H/p.R^2
  apply LongTails.Proofs.SeparableLogisticDimension.upper (fun p => budget p (0 : Fin 1)) η (fun _ => rfl)
  intro p hp I
  have ⟨n5,hc,ep,_,_,_⟩ := hp
  by_cases coarse : 1/Real.sqrt p.ε ≤ (p.n:ℝ)
  · simp only [budget,η,ite_eq_left coarse]
    have low := coarse_hit p hp coarse I
    exact ⟨low.1,later I.val _ (Nat.ceil_mono (by linarith)) low.2⟩
  have fine := lt_of_not_ge coarse
  obtain ⟨scalar,rank,samples⟩ := fine_hits hp fine I
  have ranked := choose_hit I rank samples
  have rc := rank_count ep n5 fine hc
  have ⟨many,few⟩ := rank_rate (by exact_mod_cast n5 : 5 ≤ (p.n:ℝ)) hc (precision ep n5 fine).1
  have extend {x : ℝ} (h : (rankCount p:ℝ) ≤ x) :=
    later I.val _ ((min_le_left _ _).trans (Nat.cast_le (α:=ℝ) |>.mp (h.trans (Nat.le_ceil _)))) ranked.2
  simp only [budget,η,ite_eq_right coarse]
  split
  · split
    · exact ⟨ranked.1,extend (rc.trans many)⟩
    rename_i hk
    split
    · rename_i band
      have h := middle_count hp fine (le_of_not_gt hk) (lt_min_iff.mp band).1
      exact ⟨scalar.1,later I.val _ (h.trans (Nat.floor_le_ceil _)) scalar.2⟩
    split <;> exact scalar
  · rename_i hn
    split
    · exact ⟨ranked.1,extend (rc.trans (few (le_of_not_ge hn)))⟩
    split
    · rename_i room
      have best := best_hit hp fine I le_rfl
      exact ⟨best.1,later I.val _ ((min_le_right ..).trans (visits_rate hp fine room)) best.2⟩
    · exact scalar

end OracleTemplate.LogisticTargetLossRefined
