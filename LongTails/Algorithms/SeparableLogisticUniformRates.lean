import LongTails.Algorithms.SeparableLogisticPracticalScale
import LongTails.Algorithms.SeparableLogisticThermalRate
import LongTails.Algorithms.SeparableLogisticLossGD
import LongTails.Algorithms.SeparableLogisticDistributionRate
import LongTails.Algorithms.SeparableLogisticBinomialRate
import LongTails.Algorithms.SeparableLogisticTripleRate
import LongTails.Algorithms.SeparableLogisticFirstRate

namespace LongTails.Algorithms.SeparableLogisticUniformRates

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticLossGD

def squareStep (p : Params) : Prop :=
  let H := 1/Real.sqrt p.ε
  let L := 1+Real.log H
  let c := (p.R/p.γ)^2
  (p.n:ℝ)≤H ∧ ((128*L≤(p.n:ℝ) ∧ 2^76*L^3≤c) ∨ (4≤(p.n:ℕ) ∧ H≤c))

noncomputable def finiteCount (p : Params) : ℕ :=
  let N := (p.n:ℝ)
  let c := (p.R/p.γ)^2
  let d := Real.log (1+1/(8*c))
  let J := ⌊Real.log (min (16*c) (max 2 (2/(N*p.ε))))/d⌋₊+1
  let K := ⌊Real.log (16*c*max N (1/p.ε))/d⌋₊+2
  ⌈16*N*c⌉₊+(⌈8*N*c⌉₊+1+J*(2*K^((p.n:ℕ)-2)))+1

noncomputable def finiteRate (p : Params) : ℝ :=
  let m := min (1/2) ((p.n:ℝ)*p.ε/2)
  scale (p.γ/(2*p.R)) m p.n (finiteCount p)*(p.n:ℝ)/p.R^2

noncomputable def threeRate (p : Params) : ℝ :=
  let N := (p.n:ℝ)
  let m := min (1/2) (N*p.ε/2)
  let κ := 1/(512*N)
  let θ := κ*m/(8*N)
  let B := max (2/m) (max (128/θ) (4/(θ*κ*m)))
  B*N/p.R^2

noncomputable def generalCount (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  let N := (p.n:ℝ)
  let D := Real.log (2/p.ε)/p.ε
  let H := 1/Real.sqrt p.ε
  let L := Real.log (16*c*max N (1/p.ε))
  let W := 9*c*Real.log (260*c*L) ≤ Real.log N
  let M := min (if W then N else max N H) D
  min ⌈2144*c*M⌉₊ (sparseCount (4*c) N p.ε)

open scoped Classical in
noncomputable def uniformRate (p : Params) : ℝ :=
  if SeparableLogisticThermalRate.regime p then SeparableLogisticThermalRate.rate p
  else if (p.R/p.γ)^2<SeparableLogisticFirstRate.limit p then SeparableLogisticFirstRate.rate p
  else if squareStep p then (1/Real.sqrt p.ε)/p.R^2
  else if LongTails.Algorithms.SeparableLogisticDistributionRate.sampleRange p then
    let c := (p.R/p.γ)^2
    let β := max 0 (1-2/c)
    let M := min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)
    let T := 128+⌈2^30*(max 0 (c-2)*(Real.log 2-p.ε)*M)⌉₊
    if (p.n:ℕ)=3 ∧ c≤33/4 ∧ 10^8≤T then SeparableLogisticTripleRate.rate p
    else if 1≤(p.n:ℝ)^2*p.ε ∨ 7*p.R≤10*p.γ then rate p else SeparableLogisticDistributionRate.rate p
  else if (p.n:ℕ)=3 ∧ 33/4<(p.R/p.γ)^2 ∧ (p.R/p.γ)^2≤33/4+1/10^6 then
    SeparableLogisticTripleRate.boundaryRate p
  else if Real.log 2-p.ε ≤ 1/32 then rate p
  else if (p.n:ℕ)=2 then finiteRate p
  else if 7*p.R ≤ 10*p.γ then rate p
  else if 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2 then
    if (p.n:ℝ) ≤ Real.log (2/p.ε)/p.ε then threeRate p else rate p
  else if (p.n:ℕ)=3 ∧ (p.R/p.γ)^2≤33/4 ∧ 10^8≤min (SeparableLogisticBinomialRate.count p)
      (min (finiteCount p) (min (generalCount p) (SeparableLogisticDistributionRate.count p))) then
    SeparableLogisticTripleRate.rate p
  else if SeparableLogisticBinomialRate.count p ≤ min (finiteCount p) (min (generalCount p) (SeparableLogisticDistributionRate.count p)) then
    SeparableLogisticBinomialRate.rate p
  else if finiteCount p ≤ min (generalCount p) (SeparableLogisticDistributionRate.count p) then finiteRate p
  else if generalCount p ≤ SeparableLogisticDistributionRate.count p then rate p
  else SeparableLogisticDistributionRate.rate p

open scoped Classical in
noncomputable def horizon (p : Params) : ℕ :=
  let c := (p.R/p.γ)^2
  let Δ := Real.log 2-p.ε
  let H := 1/Real.sqrt p.ε
  if LongTails.Algorithms.SeparableLogisticThermalRate.regime p then ⌈c*min (2144*H) (2^62*c*(1+Real.log (max 1 (H/c))))⌉₊
  else if c<LongTails.Algorithms.SeparableLogisticFirstRate.limit p then 1
  else if squareStep p then ⌈2144*c*(1/Real.sqrt p.ε)⌉₊
  else if LongTails.Algorithms.SeparableLogisticDistributionRate.sampleRange p then
    let T := 128+⌈2^30*SeparableLogisticPracticalScale.scale p.n c p.ε⌉₊
    if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) T else T
  else if (p.n:ℕ)=3 ∧ 33/4<c ∧ c≤33/4+1/10^6 then
    LongTails.Algorithms.SeparableLogisticTripleRate.boundaryCount p.ε (c-33/4)
  else if Δ ≤ 1/32 then ⌈1024*c*Δ⌉₊
  else if (p.n:ℕ)=2 then ⌈65536*Δ*c*(1+Real.log (min c (1/p.ε)))⌉₊+1
  else if 7*p.R ≤ 10*p.γ then
    let β := 1-2*(p.γ/p.R)^2
    ⌈2^24*β*min (p.n:ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)⌉₊+6
  else if 3-1/(512*(p.n:ℝ)) ≤ 9*(p.γ/p.R)^2 then
    ⌈10000*min (p.n:ℝ) (Real.log (2/p.ε)/p.ε)⌉₊+3
  else
    let T := min (LongTails.Algorithms.SeparableLogisticBinomialRate.count p)
      (min (finiteCount p) (min (generalCount p) (LongTails.Algorithms.SeparableLogisticDistributionRate.count p)))
    if (p.n:ℕ)=3 ∧ c≤33/4 then min (10^8) T else T

noncomputable def uniformAlgorithm (p : Params) := gd p (uniformRate p)

end LongTails.Algorithms.SeparableLogisticUniformRates
