import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticPairedRing

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticPairedRing
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDPairedRingLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let M := ⌈10*c⌉₊
  let a := ⌊c*E/336⌋₊
  let d := ⌊E/(6*Real.log c)⌋₊
  if 5 ≤ (p.n : ℕ) ∧ 100 ≤ c ∧ 50*(M : ℝ)*Real.log (1024*M*(4*(a : ℝ)^2*d+1)) ≤ Λ then a^2*d
  else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  obtain ⟨D,hD⟩ := paired_at P hp.1.2.1 hp.1.1 hp.2 η hη (b (0 : Fin 1)) (hb (0 : Fin 1))
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDPairedRingLowerBound
