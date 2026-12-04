import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticRingBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRingBudget
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDDeepRingLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  let g := p.γ/p.R
  let L := Real.log (1/(2*(p.n : ℝ)*p.ε))
  (Finset.range p.n).sup fun r =>
    let N := (p.n : ℝ)-r
    let κ := N-(2*r+N)*g
    let σ := 1-N*g
    let M := max 4 ⌈2*((p.n : ℝ)+N)*c/N^2⌉₊
    if 2 ≤ r ∧ r < (p.n : ℕ) ∧ 0 < κ ∧ 0 < σ then
      (min (⌊(L-24*Real.log (2^17*r^2*c/(min κ 1*σ)))/(96*r*Real.log (12/σ))⌋₊-1)
        ⌊Real.exp ((L/(27*M)-Real.log (4096*M))/r)/2⌋₊)^(r-1)
    else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  have hne : (Finset.range (p.n : ℕ)).Nonempty := ⟨0,Finset.mem_range.mpr p.n.pos⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne (deepCount p)
  have hbudget : b (0 : Fin 1) ≤ deepCount p r := by
    rw [← hr]
    exact hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := deep_at P hp.1.2.1 hp.1.1 hp.2 η hη r (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDDeepRingLowerBound
