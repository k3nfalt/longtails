import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticTripleRing

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticTripleRing
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDTripleRingLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  let Λ := Real.log (1/(2*(p.n : ℝ)*p.ε))
  let E := Λ/24-Real.log (2048*c)
  let e := ⌊E/54⌋₊
  (Finset.range p.n).sup fun j =>
    let r := 2*(j : ℝ)+3
    let M := ⌈(2*r+2)*c⌉₊
    let a := ⌊c*E/(72*r^2)⌋₊
    let d := ⌊E/(9*r*Real.log c)⌋₊
    if 2*j+3 < (p.n : ℕ) ∧ 9*r^2 ≤ c ∧
        50*(M : ℝ)*Real.log (1024*M*(2^(2*j+2)*(e : ℝ)^2*(a : ℝ)^j*(d : ℝ)^j+1)) ≤ Λ then
      e^2*a^j*d^j
    else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  have hne : (Finset.range (p.n : ℕ)).Nonempty := ⟨0,Finset.mem_range.mpr p.n.pos⟩
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne (triplesCount p)
  have hbudget : b (0 : Fin 1) ≤ triplesCount p j := by
    rw [← hj]
    exact hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := triples_at P hp.1.2.1 hp.1.1 hp.2 η hη j (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDTripleRingLowerBound
