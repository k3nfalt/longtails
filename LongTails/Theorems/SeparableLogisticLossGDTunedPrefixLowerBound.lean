import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticTunedPrefix

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticTunedPrefix
open LongTails.Proofs.SeparableLogisticStaircaseBudget (exactOracle misses)

namespace OracleTemplate.SeparableLogisticLossGDTunedPrefixLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let g := p.γ/p.R
  (Finset.range p.n).sup fun r => (Finset.range p.n).sup fun J => (Finset.range 8).sup fun i =>
    let k := (p.n:ℝ)-r
    let u := 2*(J:ℝ)+1
    let w := u*k
    let s := max ((8+(i:ℝ))/16) ((w+2*r)*g^2)
    let L := g^2+r*(g^2+s/w)^2/(s-r*g^2)
    let δ := r*s/w-k*(u-2)*L
    let a := (1-s)/((r:ℝ)-1)
    let D := min (1/8) (min ((p.n:ℝ)*g^2/4) (min (δ*w/(4*r)) δ))
    if 2≤r ∧ r<(p.n:ℕ) ∧ 4*g^2≤1 ∧ s<1 ∧ r*g^2<s ∧ L≤1 ∧ 0<δ then
      let Q := (1/(2*(p.n:ℝ)*p.ε))^(1/100:ℝ)
      let V := Q/(1024*max ((p.n:ℝ)*u) (max (1/a) (1/D)))
      (⌊Real.log V/(4*(r-1:ℕ)*Real.log (1/a))⌋₊-1)^(r-1)
    else 0

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  obtain ⟨P⟩ := hp.1.2.2
  have hne : (Finset.range (p.n : ℕ)).Nonempty := ⟨0,Finset.mem_range.mpr p.n.pos⟩
  obtain ⟨r,_,hr⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne
    (fun r => (Finset.range (p.n : ℕ)).sup fun J => (Finset.range 8).sup (tunedCount p r J))
  obtain ⟨J,_,hJ⟩ := Finset.exists_mem_eq_sup (Finset.range (p.n : ℕ)) hne
    (fun J => (Finset.range 8).sup (tunedCount p r J))
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup (Finset.range 8) ⟨0,by simp⟩ (tunedCount p r J)
  have hbudget : b (0 : Fin 1) ≤ tunedCount p r J i := by
    rw [← hi,← hJ,← hr]
    exact hb (0 : Fin 1)
  obtain ⟨D,hD⟩ := tuned_at P hp.1.2.1 hp.1.1 hp.2 η hη r J i (b (0 : Fin 1)) hbudget
  exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩

end OracleTemplate.SeparableLogisticLossGDTunedPrefixLowerBound
