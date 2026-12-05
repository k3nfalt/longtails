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
  (Finset.range p.n).sup fun j =>
    let r := 2*(j : ℝ)+2
    let M := ⌈(2*r+2)*c⌉₊
    let a := ⌊c*E/(24*r^2)⌋₊
    let d := ⌊E/(3*r*Real.log c)⌋₊
    if 2*j+2 < (p.n : ℕ) ∧ 9*r^2 ≤ c ∧
        50*(M : ℝ)*Real.log (1024*M*(2^(2*j+1)*(a : ℝ)^(j+1)*(d : ℝ)^j+1)) ≤ Λ then
      a^(j+1)*d^j
    else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  have hne : (Finset.range (p.n : ℕ)).Nonempty := ⟨0,Finset.mem_range.mpr p.n.pos⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne (pairsCount p)
  have hbudget : b (0 : Fin 1) ≤ pairsCount p j := by
    rw [← hj]
    exact hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := pairs_at P hp.1.2.1 hp.1.1 hp.2 η hη j (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDPairedRingLowerBound
