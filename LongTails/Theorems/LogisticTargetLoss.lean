import LongTails.Setups.LogisticTargetLoss
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.LogisticTargetLoss
open LongTails.Setups.LogisticTargetLoss

def LongTails.Theorems.LogisticTargetLoss.binom {d : ℕ} (K : ℕ) (i : Fin d) : ℕ := K.choose i.val

open LongTails.Theorems.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetLoss

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetLoss.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let H := 1/Real.sqrt p.ε
  let L := Real.log H
  let G := 2^91*L
  let Δ := Real.log 2 - p.ε
  let M := min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)
  let low := if Δ ≤ 1/32 then ⌈1024*κ*Δ⌉₊ else ⌈2144*κ*M⌉₊
  let rank :=
    let d := ⌊κ-1/(512*(p.n : ℝ)*κ)⌋₊-2
    let J := ⌊Real.log (16*κ)/Real.log 2⌋₊+1
    let K := ⌊Real.log (16*κ*max (p.n : ℝ) (1/p.ε))/Real.log 2⌋₊+1
    ⌈16*(p.n : ℝ)*κ⌉₊+2*J*(∑ i : Fin (d+1), binom K i)+2
  let samples :=
    let g := p.γ/(2*p.R)
    let m := min (1/2) ((p.n : ℝ)*p.ε/2)
    let A := 2*(p.n : ℝ)/g^2
    let K := ⌊Real.log (A/m)/Real.log (1+g^2/2)⌋₊+1
    let J := ⌊A/min (1/2) (g^2*(p.n : ℝ)/4)⌋₊+1
    1+J*(2*(K+1)^((p.n : ℕ)-2))
  let middle := ⌈2144*κ*H⌉₊
  let cubic := middle
  let large := middle
  if H ≤ (p.n : ℝ) then low
  else if G ≤ (p.n : ℝ) then
    if κ < G then rank
    else if κ < min (L^3) H then middle
    else if κ < H then cubic
    else large
  else if κ ≤ (p.n : ℝ) then rank
  else if κ < H then samples
  else large

theorem result : Convergence LongTails.Setups.LogisticTargetLoss.spec budget := by
  apply upper (fun p => budget p (0 : Fin 1))
  intro row p hp I
  simp only [budget, binom, Fin.sum_univ_eq_sum_range, table_cases p, regime_eq hp.2.2.2]
  cases row with
  | low => exact low_hit p hp I
  | rank | fewRank =>
    have rp := (LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.1.2.1).1
    exact LongTails.Proofs.SeparableLogisticBinomialHitting.hit I rp hp.1.1.2.1 hp.1.1.1
      ((by norm_num : (3:ℝ) ≤ 64).trans hp.2.2.1)
  | fewSamples => exact sample_hit I hp.1.1.1 hp.1.1.2.1
  | middle | cubic | large | fewLarge =>
    exact high_hit I hp.1.1.1 hp.1.2 hp.1.1.2.1 hp.2.2.2.1.le

end OracleTemplate.LogisticTargetLoss
