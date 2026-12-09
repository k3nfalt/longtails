import LongTails.Setups.LogisticTargetFewRank
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetFewRank

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetFewRank.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let κ := (p.R / p.γ)^2
  let n : ℝ := p.n
  let d := ⌊κ-1/(512*n*κ)⌋₊-2
  let J := ⌊Real.log (16*κ)/Real.log 2⌋₊+1
  let K := ⌊Real.log (16*κ*max n (1/p.ε))/Real.log 2⌋₊+1
  ⌈16*n*κ⌉₊+2*J*(∑ i ∈ Finset.range (d+1), K.choose i)+2

theorem result : Convergence LongTails.Setups.LogisticTargetFewRank.spec budget := by
  apply upper (row := .fewRank) (fun p => budget p (0 : Fin 1))
  intro p hp I
  have rp := (LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.1.2.1).1
  exact LongTails.Proofs.SeparableLogisticBinomialHitting.hit I rp hp.1.1.2.1 hp.1.1.1
    ((by norm_num : (3:ℝ) ≤ 64).trans hp.2.2.1)

end OracleTemplate.LogisticTargetFewRank
