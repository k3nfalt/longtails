import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Proofs.LogisticNeighborUpper
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Proofs.LogisticNeighborMisses
open LongTails.Proofs.LogisticNeighborUpper
open LongTails.Proofs.SeparableLogisticSquare

namespace OracleTemplate.LogisticTargetLossSimple

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91*L
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  let low := ⌈2^17*κ*Δ*M⌉₊
  let rank := ⌊Real.exp ((κ+4)*Real.log (512*(p.n : ℝ)*κ*(1+L)))⌋₊
  let middle := ⌊Real.exp (2*L)⌋₊
  let cubic := ⌈2144*κ*H⌉₊
  let large := ⌈2144*κ*H⌉₊
  let samples := ⌊Real.exp ((2*(p.n : ℝ)+4)*Real.log (512*(p.n : ℝ)*κ*(1+L)))⌋₊
  if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then rank
    else if κ < min (L^3) H then middle
    else if κ < H then cubic
    else large
  else if κ ≤ (p.n : ℝ) then rank
  else if κ < H then samples
  else large

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  let η (p : Params) : ℝ :=
    let κ := (p.R / p.γ)^2
    let H := 1/Real.sqrt p.ε
    let G := 2^91*Real.log H
    if H ≤ (p.n : ℝ) then LongTails.Algorithms.LogisticTargetLoss.lowStep p
    else if G ≤ (p.n : ℝ) then
      if κ < G then rankStep p
      else H/p.R^2
    else if κ ≤ (p.n : ℝ) then rankStep p
    else if κ < H then sampleRate p
    else H/p.R^2
  apply LongTails.Proofs.SeparableLogisticDimension.upper (fun p => budget p (0 : Fin 1)) η (fun _ => rfl)
  intro p hp I
  have ⟨n5, hc, ep, _, _, _⟩ := hp
  by_cases coarse : 1/Real.sqrt p.ε ≤ (p.n : ℝ)
  · simpa only [budget, η, ite_eq_left coarse] using coarse_hit p hp coarse I
  have fine := lt_of_not_ge coarse
  obtain ⟨scalar, rank, samples⟩ := fine_hits hp fine I
  have rankBound := later I.val _ (Nat.le_floor (rank_count ep n5 fine hc)) rank.2
  have sampleBound := later I.val _ (Nat.le_floor (sample_count ep n5 fine hc)) samples.2
  have middle (gate : 2^91*Real.log (1/Real.sqrt p.ε) ≤ (p.R/p.γ)^2)
      (band : (p.R/p.γ)^2 < min ((Real.log (1/Real.sqrt p.ε))^3) (1/Real.sqrt p.ε)) :=
    later I.val _ (middle_count hp fine gate (lt_min_iff.mp band).1) scalar.2
  simp only [budget, η, ite_eq_right coarse, ite_self]
  split_ifs <;> first
    | exact ⟨rank.1, rankBound⟩
    | exact scalar
    | exact ⟨samples.1, sampleBound⟩
    | exact ⟨scalar.1, middle (le_of_not_gt (by assumption)) (by assumption)⟩

end OracleTemplate.LogisticTargetLossSimple
