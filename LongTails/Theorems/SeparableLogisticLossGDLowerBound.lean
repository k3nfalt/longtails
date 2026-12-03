import LongTails.Setups.SeparableLogisticLossGDBelowInitial
import LongTails.Proofs.SeparableLogisticLowerExecution
import LongTails.Proofs.SeparableLogisticFiniteBudget
import LongTails.Proofs.SeparableLogisticPolynomialHorizon
import LongTails.Proofs.SeparableLogisticWideHorizon
import LongTails.Proofs.SeparableLogisticTimerHorizon

open LongTails.Setups.SeparableLogisticLossGDBelowInitial
open LongTails.Proofs.SeparableLogisticLowerExecution

namespace OracleTemplate.SeparableLogisticLossGDLowerBound

noncomputable def budget : (let S := spec; S.Params → Fin S.numOracles → ℕ) := fun p _ =>
  let g := p.γ/p.R
  let r := (p.n : ℕ)-1
  let A := if 512 ≤ (p.n : ℕ) ∧ p.ε ≤ 1/512 ∧ g ≤ 1/8 then
      ⌊min (p.n : ℝ) (Real.log (1/(16*p.ε))/p.ε)/(2^34*(g)^2)⌋₊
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
  let L := 1+Real.log H
  let q : ℝ := if (p.n : ℝ) ≤ H ∧ 128*L^2 ≤ (p.n : ℝ) then
    if 2^76*g^2*L^3 ≤ 1 ∧ 2^1024 ≤ H*g^4 then 1/2^440
    else if 256*L^2 ≤ (p.n : ℝ) ∧ 2^4096 ≤ H ∧ H*g^2 ≤ 1 ∧ 2^64*Real.log (1/g^2) ≤ H^(3/4:ℝ) then 1/2^512
    else if 2^800*g^2*L^3 ≤ 1 ∧ 2^4096 ≤ H*g^(15/14:ℝ) then 1/2^18000 else 0
    else 0
  max ⌊q*H/g^2⌋₊ (max P (max A F))

theorem result : NonConvergence LongTails.Setups.SeparableLogisticLossGDBelowInitial.spec budget := by
  intro p hp A hA b hb
  obtain ⟨η,hη,rfl⟩ := hA
  let F := LongTails.Proofs.SeparableLogisticFiniteBudget.count p
  by_cases ht : b (0 : Fin 1) ≤ F
  · obtain ⟨P⟩ := hp.1.2.2
    obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticFiniteBudget.hard_at P hp.1.2.1 hp.1.1 hp.2 η hη _ ht
    exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
  · have hh := hb (0 : Fin 1)
    unfold budget at hh
    dsimp only at hh
    obtain h|hh := le_max_iff.mp hh
    · have factor (x y z : ℝ) : 1/x*y/z=y/(x*z) := by ring
      split at h
      next hq =>
        obtain ⟨hnH,hn⟩ := hq
        obtain ⟨I⟩ := hp.1.2.2
        obtain ⟨hR,_⟩ := LongTails.Proofs.SeparableLogisticNormalization.rows_scaled I hp.1.2.1
        have hg := div_pos hp.1.2.1 hR
        split at h
        next hc =>
          obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticWideHorizon.first I hg hR (by field_simp)
            hη hp.1.1 hp.2 (by rw [div_pow,one_pow,Real.sq_sqrt hp.1.1.le]; field_simp [hp.1.1.ne']) hnH hn hc.1 hc.2
          exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b (hD _ (by simpa only [factor] using h))⟩
        next _ =>
          split at h
          next hc =>
            obtain ⟨hsize,hH,hs,hlog⟩ := hc
            obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticTimerHorizon.hard I hg hR (by field_simp)
              hη hp.1.1 hp.2 (by rw [div_pow,one_pow,Real.sq_sqrt hp.1.1.le]; field_simp [hp.1.1.ne'])
              hnH hH hs hlog hsize
            exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b (hD _ (by simpa only [factor] using h))⟩
          next _ =>
            split at h
            next hc =>
              obtain ⟨D,hD⟩ := LongTails.Proofs.SeparableLogisticWideHorizon.second I hg hR (by field_simp)
                hη hp.1.1 hp.2 (by rw [div_pow,one_pow,Real.sq_sqrt hp.1.1.le]; field_simp [hp.1.1.ne']) hnH hn hc.1 hc.2
              exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b (hD _ (by simpa only [factor] using h))⟩
            next _ => exact (ht ((by simpa only [zero_mul,zero_div,Nat.floor_zero] using h : b (0 : Fin 1) ≤ 0).trans (Nat.zero_le _))).elim
      next _ => exact (ht ((by simpa only [zero_mul,zero_div,Nat.floor_zero] using h : b (0 : Fin 1) ≤ 0).trans (Nat.zero_le _))).elim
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
      · obtain ⟨D,hD⟩ := instance_at_budget p hp.1.1 hp.2 hp.1.2.1 hp.1.2.2 η hη (b (0 : Fin 1))
          (by convert h using 1; norm_num)
        exact ⟨D,exactOracle D,fun _ _ _ => rfl,misses D η b hD⟩
      · apply (ht _).elim
        have hmax (x : ℕ) : max 1 x-1=x-1 := by omega
        simpa only [F,LongTails.Proofs.SeparableLogisticFiniteBudget.count,hmax,show (2:ℝ)^22=4194304 by norm_num] using h

end OracleTemplate.SeparableLogisticLossGDLowerBound
