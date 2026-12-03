import LongTails.Setups.SeparableLogisticLossGD
import LongTails.Proofs.SeparableLogisticMinority
import LongTails.Proofs.SeparableLogisticAngles
import LongTails.Proofs.SeparableLogisticLowerExecution
import LongTails.Proofs.SeparableLogisticFiniteBudget
import LongTails.Proofs.SeparableLogisticPolynomialHorizon
import LongTails.Proofs.SeparableLogisticFineProfile

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace OracleTemplate.SeparableLogisticLossGDLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  if 7*p.R ≤ 10*p.γ then
    let β := 1-2*(p.γ/p.R)^2
    ⌊β*min (p.n : ℝ) (max 1 (β*Real.log (2/p.ε))/p.ε)/2^17⌋₊
  else
    let c := (p.R/p.γ)^2
    let g := p.γ/p.R
    let r := (p.n : ℕ)-1
    let A := if 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ g ≤ 7/10 then
        ⌊c*min (p.n : ℝ) (Real.log (2/p.ε)/p.ε)/2^35⌋₊
      else if 2 ≤ (p.n : ℕ) ∧ g ≤ 1/8 then
        ⌊(Real.log 2-p.ε)*(p.R/p.γ)^2/2^20⌋₊
      else if 2 ≤ (p.n : ℕ) ∧ (p.n : ℝ)*p.ε < Real.log 2 ∧ 2*(g)^2 ≤ 1 then
        ⌊((p.n : ℝ)-1)*(1-2*(g)^2)/2⌋₊ else 0
    let F := if 2 ≤ r ∧ g ≤ 1/8 ∧ 24*((r : ℝ)*g)^2 ≤ 1 then
      let m := max 1 ⌊Real.log (1/(2*(p.n : ℝ)*p.ε))/(400*r*Real.log ((2:ℝ)^22*r/g^2))⌋₊
      (m-1)^(r-1)
      else 0
    let P := if (p.n : ℕ)=10*⌊(p.n : ℝ)/10⌋₊ ∧ g ≤ 1/2^128 ∧ p.ε ≤ g^17/65536 then ⌊1/(256*g^2)⌋₊^4 else 0
    let H := 1/Real.sqrt p.ε
    let W := 9*c*Real.log (260*c*Real.log (16*c*max (p.n : ℝ) (1/p.ε))) ≤ Real.log (p.n : ℝ)
    let M := min (if W then (p.n : ℝ) else max (p.n : ℝ) H) (Real.log (2/p.ε)/p.ε)
    let Y := min H (Real.exp (min ((p.n : ℝ)/128) (c/(81*2^78))-1))
    let L := 1+Real.log Y
    let X := 2^40*g*L*Real.sqrt L
    let Q := if (p.n : ℝ) ≤ Y then
      ⌊c*min M Y/(2^18000*Real.exp (3*max 0 (X-4))*max 1 (Real.log c/Y))⌋₊ else 0
    max Q (max P (max A F))

set_option exponentiation.threshold 8192 in
theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGD.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  by_cases hc : 7*p.R ≤ 10*p.γ
  · obtain ⟨I⟩ := hp.1.2.2
    obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
    have h := hb (0 : Fin 1)
    simp only [budget,ite_eq_left hc] at h
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticMinority.critical_at_budget I hp.1.1 hp.2 hp.1.2.1 hR
      hη hc _ h
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  let F := LongTails.Proofs.SeparableLogisticFiniteBudget.count p
  by_cases ht : b (0 : Fin 1) ≤ F
  · obtain ⟨P⟩ := hp.1.2.2
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticFiniteBudget.hard_at P hp.1.2.1 hp.1.1 hp.2 η hη _ ht
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  · have hh := hb (0 : Fin 1)
    simp only [budget,ite_eq_right hc] at hh
    obtain h|hh := le_max_iff.mp hh
    · split at h
      next hn =>
        obtain ⟨I⟩ := hp.1.2.2
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
        have hg := div_pos hp.1.2.1 hR
        have hγR : p.γ/p.R ≤ 1 := by
          rw [div_le_one hR]
          let i : Fin p.n := 0
          have hr := (LongTails.Proofs.SeparableLogisticComparator.norm_signed_le I.val i).trans_eq I.property.2
          have hm := (LongTails.Proofs.SeparableLogisticAngles.pair_margin I i i).trans (norm_add_le _ _)
          linarith only [hr,hm]
        have hc : (p.R/p.γ)^2=1/(p.γ/p.R)^2 := by field_simp
        rw [hc] at hn h
        obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticFineProfile.proxy I hg hγR hR
          (by field_simp) hη (H := 1/Real.sqrt p.ε)
          (by rw [div_pow,one_pow,Real.sq_sqrt hp.1.1.le]; field_simp [hp.1.1.ne'])
          (by positivity [hp.1.1]) (b (0 : Fin 1)) hn h
        exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
      next _ => exact (ht (h.trans (Nat.zero_le _))).elim
    obtain h|h := le_max_iff.mp hh
    · split at h
      next hpq =>
        obtain ⟨hn,hg,hε⟩ := hpq
        obtain ⟨I⟩ := hp.1.2.2
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
        obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticPolynomialHorizon.hard ⟨_,hn⟩
          (div_pos hp.1.2.1 hR) hg hR (by field_simp) hη hp.2 hp.1.1 hε
        exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b (hD _ h)⟩
      next _ => exact (ht (h.trans (Nat.zero_le _))).elim
    · obtain h|h := le_max_iff.mp h
      · obtain ⟨I⟩ := hp.1.2.2
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
        by_cases hm : 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ p.γ/p.R ≤ 7/10
        · rw [ite_eq_left hm] at h
          by_cases hs : p.γ/p.R ≤ 1/8
          · obtain ⟨D,hD⟩ := instance_at_budget p hp.1.1 hp.2 hp.1.2.1 hp.1.2.2 η hη (b (0 : Fin 1))
              (by
                rw [ite_eq_left ⟨hm.1,hm.2.1,hs⟩]
                exact h.trans (profile_floor (by positivity) hp.1.1 hm.2.1 hR hp.1.2.1))
            exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
          · obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticMinority.at_budget I hm.1 hp.1.1 hp.2
              hp.1.2.1 hR (le_of_not_ge hs) hm.2.2 hη _ h
            exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
        · rw [ite_eq_right hm] at h
          obtain ⟨D,hD⟩ := instance_at_budget p hp.1.1 hp.2 hp.1.2.1 hp.1.2.2 η hη (b (0 : Fin 1))
            (by
              rw [ite_eq_right (show ¬(512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ p.γ/p.R ≤ 1/8) from
                fun w => hm ⟨w.1,w.2.1,by linarith only [w.2.2]⟩)]
              convert h using 1; norm_num)
          exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
      · apply (ht _).elim
        have hmax (x : ℕ) : max 1 x-1=x-1 := by omega
        simpa only [F,LongTails.Proofs.SeparableLogisticFiniteBudget.count,hmax,show (2:ℝ)^22=4194304 by norm_num] using h

end OracleTemplate.SeparableLogisticLossGDLowerBound
