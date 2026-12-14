import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.LogisticTargetCounting

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.LogisticTargetLoss
open LongTails.Proofs.LogisticTargetMisses
open LongTails.Proofs.SeparableLogisticExecution

namespace OracleTemplate.LogisticTargetLoss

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
  let linear := ⌈2144*κ*H⌉₊
  let samples := ⌊Real.exp ((2*(p.n : ℝ)+4)*Real.log (512*(p.n : ℝ)*κ*(1+L)))⌋₊
  if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then rank else linear
  else if κ ≤ (p.n : ℝ) then rank
  else if κ < H then samples
  else linear

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  let η (p : Params) : ℝ :=
    let κ := (p.R / p.γ)^2
    let H := 1/Real.sqrt p.ε
    let G := 2^91*Real.log H
    if H ≤ (p.n : ℝ) then lowStep p
    else if G ≤ (p.n : ℝ) then if κ < G then rankStep p else fineStep p
    else if κ ≤ (p.n : ℝ) then rankStep p
    else if κ < H then sampleStep p
    else fineStep p
  apply upper (fun p => budget p (0 : Fin 1)) η
  intro p hp I
  have ⟨n5, hc, ep, eu, gp, _⟩ := hp
  by_cases coarse : 1/Real.sqrt p.ε ≤ (p.n : ℝ)
  · simpa only [budget, η, ite_eq_left coarse] using low_hit p hp coarse I
  have fine := lt_of_not_ge coarse
  have e1 : p.ε < 1 := by linarith only [eu, Real.log_two_lt_d9]
  let Q := 512*(p.n : ℝ)*(p.R/p.γ)^2*(1+Real.log (1/Real.sqrt p.ε))
  have room := few_rows ep e1 fine
  have scalar := high_hit I ep gp n5 fine.le
  have rank : 0 < rankStep p ∧
      loss I.val ((stoppedStep I.val (rankStep p))^[⌊Real.exp (((p.R/p.γ)^2+4)*Real.log Q)⌋₊] 0) ≤ p.ε := by
    obtain ⟨pos, j, hj, good⟩ := rank_hit I gp ep e1 room (by linarith only [hc])
    exact ⟨pos, stopped_reaches _ _ (hj.trans (Nat.le_floor (rank_count ep n5 fine hc))) good⟩
  have sample : 0 < sampleStep p ∧
      loss I.val ((stoppedStep I.val (sampleStep p))^[⌊Real.exp ((2*(p.n : ℝ)+4)*Real.log Q)⌋₊] 0) ≤ p.ε := by
    obtain ⟨pos, j, hj, good⟩ := sample_hit I gp ep e1 room (by linarith only [hc])
    exact ⟨pos, stopped_reaches _ _ (hj.trans (Nat.le_floor (sample_count ep n5 fine hc))) good⟩
  simp only [budget, η, ite_eq_right coarse]
  split_ifs <;> first
    | exact rank
    | exact scalar
    | exact sample

end OracleTemplate.LogisticTargetLoss
