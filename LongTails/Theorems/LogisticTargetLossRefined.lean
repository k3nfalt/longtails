import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticDimension
import LongTails.Proofs.LogisticWordVisitChoice

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Proofs.LogisticTargetMisses
open LongTails.Proofs.SeparableLogisticSquare

namespace OracleTemplate.LogisticTargetLossRefined

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91*L
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  let low := ⌈2^17*κ*Δ*M⌉₊
  let rank := ⌊5*(p.n : ℝ)*κ + (4+8*L/κ)^(κ+1)⌋₊
  let middle := ⌊Real.exp (2*L)⌋₊
  let cubic := ⌈2144*κ*H⌉₊
  let large := ⌈2144*κ*H⌉₊
  let samples := ⌊5*(p.n : ℝ)*κ + κ^2*(3+22*κ*(L+Real.log κ)/((p.n : ℝ)-2))^((p.n : ℕ)-2)⌋₊
  let K := ⌊Real.log (4*κ/p.ε)/Real.log 2⌋₊+1
  let J := 3+⌈Real.log (8*κ^2)/Real.log 2⌉₊
  let n := (p.n : ℕ)
  let visits := ⌈4*p.n*κ⌉₊+2*J*(K+(n-2)).choose (n-2)*(⌊64*κ⌋₊+(n-1)).choose (n-1)+1
  if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then min rank samples
    else if κ < min (L^3) H then middle
    else if κ < H then cubic
    else large
  else if κ ≤ (p.n : ℝ) then min rank samples
  else if κ < H then min samples (min visits large)
  else large

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  let η (p : Params) : ℝ :=
    let κ := (p.R / p.γ)^2
    let H := 1/Real.sqrt p.ε
    let G := 2^91*Real.log H
    if H ≤ (p.n : ℝ) then LongTails.Algorithms.LogisticTargetLoss.lowStep p
    else if G ≤ (p.n : ℝ) then
      if κ < G then (if rankCount p ≤ sampleCount p then rankStep p else sampleRate p)
      else H/p.R^2
    else if κ ≤ (p.n : ℝ) then (if rankCount p ≤ sampleCount p then rankStep p else sampleRate p)
    else if κ < H then bestStep p
    else H/p.R^2
  apply LongTails.Proofs.SeparableLogisticDimension.upper (fun p => budget p (0 : Fin 1)) η (fun _ => rfl)
  intro p hp I
  have ⟨n5, hc, ep, _, _, _⟩ := hp
  by_cases coarse : 1/Real.sqrt p.ε ≤ (p.n : ℝ)
  · simpa only [budget, η, ite_eq_left coarse] using coarse_hit p hp coarse I
  have fine := lt_of_not_ge coarse
  obtain ⟨scalar, rank, samples⟩ := fine_hits hp fine I
  have rc := Nat.le_floor (rank_count ep n5 fine hc)
  have sc := Nat.le_floor (sample_count ep n5 fine hc)
  have best := best_hit hp fine I sc
  have bothRank (h : rankCount p ≤ sampleCount p) :=
    later I.val _ (le_min rc (h.trans sc)) rank.2
  have bothSample (h : ¬ rankCount p ≤ sampleCount p) :=
    later I.val _ (le_min ((le_of_not_ge h).trans rc) sc) samples.2
  have middle (gate : 2^91*Real.log (1/Real.sqrt p.ε) ≤ (p.R/p.γ)^2)
      (band : (p.R/p.γ)^2 < min ((Real.log (1/Real.sqrt p.ε))^3) (1/Real.sqrt p.ε)) :=
    later I.val _ (middle_count hp fine gate (lt_min_iff.mp band).1) scalar.2
  simp only [budget, η, ite_eq_right coarse, ite_self]
  split_ifs <;> first
    | exact ⟨rank.1, bothRank (by assumption)⟩
    | exact ⟨samples.1, bothSample (by assumption)⟩
    | exact scalar
    | exact best
    | exact ⟨scalar.1, middle (le_of_not_gt (by assumption)) (by assumption)⟩

end OracleTemplate.LogisticTargetLossRefined
