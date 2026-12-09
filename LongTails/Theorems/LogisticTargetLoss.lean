import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Setups.SeparableLogisticLossGD

def LongTails.Theorems.LogisticTargetLoss.binom {d : ℕ} (K : ℕ) (i : Fin d) : ℕ := K.choose i.val

open LongTails.Theorems.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetLoss

local macro "rankCount(" n:term "," κ:term "," ε:term ")" : term =>
  `(let d := ⌊$κ-1/(512*$n*$κ)⌋₊-2
   let J := ⌊Real.log (16*$κ)/Real.log 2⌋₊+1
   let K := ⌊Real.log (16*$κ*max $n (1/$ε))/Real.log 2⌋₊+1
   ⌈16*$n*$κ⌉₊+2*J*(∑ i : Fin (d+1), binom K i)+2)

local macro "sampleCount(" p:term ")" : term =>
  `(let g := ($p).γ/(2*($p).R)
   let m := min (1/2) ((($p).n : ℝ)*($p).ε/2)
   let A := 2*(($p).n : ℝ)/g^2
   let K := ⌊Real.log (A/m)/Real.log (1+g^2/2)⌋₊+1
   let J := ⌊A/min (1/2) (g^2*(($p).n : ℝ)/4)⌋₊+1
   1+J*(2*(K+1)^((($p).n : ℕ)-2)))

noncomputable def budget :
    (let S := LongTails.Setups.SeparableLogisticLossGD.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91*L
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  let low := if Δ ≤ 1/32 then ⌈1024*κ*Δ⌉₊ else ⌈2144*κ*M⌉₊
  let rank := rankCount((p.n : ℝ), κ, p.ε)
  let middle := ⌈2144*κ*H⌉₊
  let cubic := middle
  let large := middle
  let samples := sampleCount(p)
  if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then rank
    else if κ < min (L^3) H then middle
    else if κ < H then cubic
    else large
  else if κ ≤ (p.n : ℝ) then rank
  else if κ < H then samples
  else large

noncomputable def stepSize (p : Params) : ℝ :=
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let G := 2^91*Real.log H
  if H ≤ (p.n : ℝ) then LongTails.Algorithms.LogisticTargetLoss.lowStep p
  else if G ≤ (p.n : ℝ) then
    if κ < G then LongTails.Algorithms.SeparableLogisticBinomialRate.rate p
    else LongTails.Algorithms.SeparableLogisticLossGD.standardRate p
  else if κ ≤ (p.n : ℝ) then LongTails.Algorithms.SeparableLogisticBinomialRate.rate p
  else if κ < H then LongTails.Algorithms.LogisticTargetLoss.sampleStep p
  else LongTails.Algorithms.SeparableLogisticLossGD.standardRate p

theorem result : Convergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  apply upper (fun p => budget p (0 : Fin 1)) stepSize
  intro p hp I
  have ⟨_, hc, ep, eu, gp, _⟩ := hp
  have rp := (LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I gp).1
  have rank := LongTails.Proofs.SeparableLogisticBinomialHitting.hit I rp gp ep
    ((by norm_num : (3:ℝ) ≤ 64).trans hc)
  by_cases coarse : 1/Real.sqrt p.ε ≤ (p.n : ℝ)
  · simpa only [budget, stepSize, ite_eq_left coarse] using low_hit p hp coarse I
  have fine := lt_of_not_ge coarse
  have scalar := high_hit I ep eu gp fine.le
  simp only [budget, stepSize, ite_eq_right coarse, ite_self, binom, Fin.sum_univ_eq_sum_range]
  split_ifs <;> first | exact rank | exact scalar | exact sample_hit I ep gp

end OracleTemplate.LogisticTargetLoss
