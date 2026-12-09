import LongTails.Proofs.SeparableLogisticPlanarHorizon
import LongTails.Proofs.SeparableLogisticCoarseInstance

namespace LongTails.Proofs.SeparableLogisticPlanarBudget

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution

lemma hard {p : Params} (P : Instance p) (hn : (p.n:ℕ)=2) (hR : 0 < p.R)
    (hγ : 0 < p.γ) (hε : 0 < p.ε) (he : p.ε < Real.log 2) (η : ℝ) (hη : 0 < η) (j : ℕ)
    (hj : j ≤ ⌊(Real.log 2-p.ε)*(p.R/p.γ)^2*(1+Real.log (min ((p.R/p.γ)^2) (1/p.ε)))/2^34⌋₊) :
    ∃ D : Instance p,p.ε < loss D.val ((stoppedStep D.val η)^[j] 0) := by
  let g := p.γ/p.R
  let c := (p.R/p.γ)^2
  let L := Real.log (min c (1/p.ε))
  let Δ := Real.log 2-p.ε
  have hg : 0 < g := div_pos hγ hR
  have hc : 0 < c := sq_pos_of_pos (div_pos hR hγ)
  have hgc : g^2*c=1 := by dsimp only [g,c]; field_simp
  have hΔ : 0 < Δ := sub_pos.mpr he
  have hΔ' : Δ ≤ 1 := by dsimp [Δ]; linarith [Real.log_two_lt_d9]
  have hL₁ : L ≤ Real.log c := Real.log_le_log (lt_min hc (one_div_pos.mpr hε)) (min_le_left _ _)
  have hL₂ : L ≤ Real.log (1/p.ε) := Real.log_le_log (lt_min hc (one_div_pos.mpr hε)) (min_le_right _ _)
  by_cases h0 : j=0
  · exact ⟨P,by simpa only [h0,Function.iterate_zero_apply,loss_zero] using he⟩
  have hpos : 0 < Δ*c*(1+L)/2^34 := by
    by_contra! h
    have hh : ⌊Δ*c*(1+L)/2^34⌋₊=0 := Nat.floor_of_nonpos h
    change j ≤ ⌊Δ*c*(1+L)/2^34⌋₊ at hj
    omega
  have hj' : (j:ℝ) ≤ Δ*c*(1+L)/2^34 := (Nat.cast_le.mpr hj).trans (Nat.floor_le hpos.le)
  by_cases hlarge : 4096 ≤ L
  · obtain ⟨D,hD⟩ := SeparableLogisticPlanarHorizon.at_budget P hn hR hγ hε he η hη L hlarge hL₁ hL₂ j
      (by
        change (j:ℝ) ≤ L/(65536*g^2)
        rw [le_div_iff₀ (by positivity)]
        have hprod := mul_le_mul_of_nonneg_right hj' (sq_nonneg g)
        have hΔL := mul_le_mul_of_nonneg_right hΔ' (show 0 ≤ 1+L by linarith)
        nlinarith only [hprod,hΔL,congrArg (fun z => Δ*(1+L)*z) hgc,hlarge])
    exact ⟨D,hD j le_rfl⟩
  by_cases hg' : g ≤ 1/8
  · apply SeparableLogisticCoarseInstance.exists_coarse p hn.ge hγ hR hg' he hε η hη j
    change (j:ℝ) ≤ Δ*c/1048576
    nlinarith only [hj',mul_le_mul_of_nonneg_left (le_of_not_ge hlarge) (mul_pos hΔ hc).le,
      mul_pos hΔ hc]
  have hc' : c ≤ 64 := by
    apply le_of_mul_le_mul_left (a:=g^2) _ (sq_pos_of_pos hg)
    rw [hgc]
    nlinarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/8) (le_of_not_ge hg') 2]
  have hcΔ : Δ*c ≤ 64 := (mul_le_mul_of_nonneg_right hΔ' hc.le).trans (by simpa using hc')
  have hsmall : (j:ℝ)<1 := by
    have hbig := mul_le_mul_of_nonneg_left (show 1+L ≤ 4097 by linarith) (mul_pos hΔ hc).le
    nlinarith only [hj',hbig,hcΔ]
  have : j<1 := by exact_mod_cast hsmall
  omega

end LongTails.Proofs.SeparableLogisticPlanarBudget
