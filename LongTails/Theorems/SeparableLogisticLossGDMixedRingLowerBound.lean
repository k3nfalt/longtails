import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticMixedRing

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticMixedRing
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDMixedRingLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (256*c^2)
  (Finset.range p.n).sup fun k =>
    let J := (k : ℝ)+1
    let M := ⌈(4*J+4)*c⌉₊
    let a := ⌊c*E/(312*J^2)⌋₊
    let d := ⌊E/(6*J*Real.log c)⌋₊
    if 2*k+4 = (p.n : ℕ) ∧ 4000*(J+1)^2 ≤ c ∧
        50*(M : ℝ)*Real.log (1024*M*(2^(2*k+2)*(a : ℝ)^(k+1)*(d : ℝ)^(k+1)+1)) ≤ Λ then
      a^(k+1)*d^(k+1)
    else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  have hne : (Finset.range (p.n : ℕ)).Nonempty := ⟨0,Finset.mem_range.mpr p.n.pos⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne (mixedCount p)
  have hbudget : b (0 : Fin 1) ≤ mixedCount p j := by
    rw [← hj]
    exact hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := mixed_at P hp.1.2.1 hp.1.1 hp.2 η hη j (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDMixedRingLowerBound
