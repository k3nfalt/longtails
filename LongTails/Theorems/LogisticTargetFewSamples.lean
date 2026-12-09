import LongTails.Setups.LogisticTargetFewSamples
import LongTails.Proofs.LogisticTargetUpper

open LongTails.Proofs.LogisticTargetLoss

namespace OracleTemplate.LogisticTargetFewSamples

noncomputable def budget :
    (let S := LongTails.Setups.LogisticTargetFewSamples.spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let n : ℝ := p.n
  let g := p.γ/(2*p.R)
  let m := min (1/2) (n*p.ε/2)
  let A := 2*n/g^2
  let K := ⌊Real.log (A/m)/Real.log (1+g^2/2)⌋₊+1
  let J := ⌊A/min (1/2) (g^2*n/4)⌋₊+1
  1+J*(2*(K+1)^((p.n : ℕ)-2))

theorem result : Convergence LongTails.Setups.LogisticTargetFewSamples.spec budget := by
  apply upper (row := .fewSamples) (fun p => budget p (0 : Fin 1))
  intro p hp I
  exact sample_hit I hp.1.1.1 hp.1.1.2.1

end OracleTemplate.LogisticTargetFewSamples
