import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticRingBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticRingBudget
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDRingLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  let L := Real.log (1/(2*(p.n : ℝ)*p.ε))
  (Finset.range p.n).sup fun r =>
    let C := r+(p.n : ℝ)^2/(((p.n : ℝ)-r)^2-r)
    let N := (p.n : ℝ)-r
    let M := max 4 (max ⌈4*c/N⌉₊ ⌈2*(p.n : ℝ)*c/N^2⌉₊)
    if 2 ≤ r ∧ 2 ≤ N ∧ 2*(r : ℝ) ≤ N^2 ∧ C < c then
      (min (⌊(L-24*Real.log (2^17*r*c/min (c-C) 1))/(96*r*Real.log (48*c/(c-C)))⌋₊-1)
        ⌊Real.exp ((L/(27*M)-Real.log (4096*M))/r)/2⌋₊)^(r-1)
    else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  have hne : (Finset.range (p.n : ℕ)).Nonempty := ⟨0,Finset.mem_range.mpr p.n.pos⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne (count p)
  have hbudget : b (0 : Fin 1) ≤ count p r := by
    rw [← hr]
    exact hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := hard_at P hp.1.2.1 hp.1.1 hp.2 η hη r (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDRingLowerBound
