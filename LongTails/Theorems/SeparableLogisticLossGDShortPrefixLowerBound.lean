import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticShortPrefix

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticShortPrefix
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDShortPrefixLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let c := (p.R/p.γ)^2
  (Finset.range p.n).sup fun r =>
    let k := (p.n:ℝ)-r
    let J := ⌈Real.sqrt (1+(r:ℝ)/k^2)/2⌉₊-1
    let u := 2*(J:ℝ)+1
    let ρ := (r:ℝ)/(u*k)^2
    let C := (1+r+2*r/(u*k))/(1-ρ)
    if 2≤r ∧ r<(p.n:ℕ) ∧ 1≤J ∧ k^2*u*(u-2)<r ∧ ρ<1 ∧ C<c then
      let s := 1-min ((1-ρ)*(1-C/c)) ((1-k^2*u*(u-2)/r)/2)
      let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
      let V := Q/(1024*max (c/r) ((p.n:ℝ)*u^2/(1-s)))
      (⌊Real.log V/(4*(r-1:ℕ)*Real.log (((r:ℝ)-1)/(1-s)))⌋₊-1)^(r-1)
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
  obtain ⟨D,hD⟩ := count_at P hp.1.2.1 hp.1.1 hp.2 η hη r (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDShortPrefixLowerBound
