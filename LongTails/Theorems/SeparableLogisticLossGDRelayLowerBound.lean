import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticLeadBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticLeadBudget
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDRelayLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let g := p.γ/p.R
  (Finset.range p.n).sup fun r => (Finset.range p.n).sup fun j => (Finset.range 17).sup fun i =>
    let k := (p.n:ℝ)-r
    let x₀ := g^2+3/(5*k)
    let y₀ := g^2+1/(5*k)
    let P₀ := j*x₀+((r:ℝ)-j)*y₀
    let ν₀ := g^2+j*x₀^2+((r:ℝ)-j)*y₀^2+g^2*P₀^2/(1-r*g^2)
    let σ := min (1-ν₀) (min (((r:ℝ)+2*j)/(5*k)-k*ν₀) (min (3*(k*ν₀)-((r:ℝ)+2*j)/(5*k)) (((r:ℝ)+8*j)/(5*k)-3*(k*ν₀))))
    let a := min (1/(4*(r:ℝ))) (σ*(1-r*g^2)^2/((r:ℝ)+2*j)^2+i/(64*r))
    let s := 1-((r:ℝ)-1)*a
    let x := g^2+(s-2*j*a+2*(1+a))/(5*k)
    let y := g^2+(s-2*j*a)/(5*k)
    let P := j*x+((r:ℝ)-j)*y
    let ν := g^2+(j*x^2+((r:ℝ)-j)*y^2+(a+g^2)*P^2/(s-r*g^2))/(1+a)
    let D := min (a/2) (min ((p.n:ℝ)*g^2/4) (min (5*k*a/(4*((r:ℝ)+2*j))) (5*(s-r*g^2)*a/(24*P))))
    if 2≤r ∧ r<(p.n:ℕ) ∧ 1≤j ∧ j<r ∧ 4*g^2≤1 ∧ 0<a ∧ r*g^2<s ∧ ν≤1 ∧
        k*ν+a≤P-r*g^2 ∧ P-r*g^2+a≤3*(k*ν) ∧ 3*(k*ν)+a≤P-r*g^2+2*j*(x-g^2) then
      let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
      let V := Q/(1024*max (p.n:ℝ) (1/D))
      (⌊Real.log V/(4*(r-1:ℕ)*Real.log (1/a))⌋₊-1)^(r-1)
    else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  have hne : (Finset.range (p.n : ℕ)).Nonempty := ⟨0,Finset.mem_range.mpr p.n.pos⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne
    (fun r => (Finset.range (p.n : ℕ)).sup fun j => (Finset.range 17).sup (relayCount p r j))
  obtain ⟨j,_,hj⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne
    (fun j => (Finset.range 17).sup (relayCount p r j))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.range 17) ⟨0,by simp⟩ (relayCount p r j)
  have hbudget : b (0 : Fin 1) ≤ relayCount p r j i := by
    rw [← hi,← hj,← hr]
    exact hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := relay_at P hp.1.2.1 hp.1.1 hp.2 η hη r j i (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDRelayLowerBound
