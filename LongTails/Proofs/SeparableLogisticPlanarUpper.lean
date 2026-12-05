import LongTails.Proofs.SeparableLogisticUniformExecution
import LongTails.Proofs.SeparableLogisticAccuracyRange

namespace LongTails.Proofs.SeparableLogisticPlanarUpper

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Algorithms.SeparableLogisticUniformRates
open LongTails.Proofs.SeparableLogisticUniformExecution
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticAccuracyRange

lemma count {p : Params} (hn : (p.n:ℕ)=2) (hc : 1 ≤ (p.R/p.γ)^2)
    (he : p.ε < Real.log 2) (hε : 0 < p.ε) (hΔ : 1/32 ≤ Real.log 2-p.ε) :
    let c := (p.R/p.γ)^2
    let L := Real.log (min c (1/p.ε))
    finiteCount p ≤ ⌈65536*(Real.log 2-p.ε)*c*(1+L)⌉₊+1 := by
  let c := (p.R/p.γ)^2
  let L := Real.log (min c (1/p.ε))
  let z := min (16*c) (max 2 (1/p.ε))
  let d := Real.log (1+1/(8*c))
  have hc₀ : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have he' : 1 ≤ 1/p.ε := (le_div_iff₀ hε).mpr (by linarith [Real.log_two_lt_d9])
  have hL : 0 ≤ L := Real.log_nonneg (le_min hc he')
  have hz₁ : 1 ≤ z := le_min (by linarith) (le_trans (by norm_num) (le_max_left _ _))
  have hz₂ : z ≤ 16*min c (1/p.ε) := by
    rw [mul_min_of_nonneg _ _ (by norm_num)]
    apply le_min (min_le_left _ _) ((min_le_right _ _).trans _)
    exact max_le (by linarith) (by linarith)
  have hlog : Real.log z ≤ 16+L := by
    have h := Real.log_le_log (zero_lt_one.trans_le hz₁) hz₂
    rw [Real.log_mul (by norm_num) (ne_of_gt (lt_min hc₀ (one_div_pos.mpr hε)))] at h
    linarith only [h,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<16)]
  have hd : 0 < d := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  have hinv : d⁻¹ ≤ 1+8*c := by
    have h := SeparableLogisticSparseRegime.inverse_log (by positivity : 0 < c/32)
    rwa [show 256*(c/32)=8*c by ring] at h
  have hj := Nat.floor_le (div_nonneg (Real.log_nonneg hz₁) hd.le)
  have hj' : (⌊Real.log z/d⌋₊:ℝ) ≤ (16+L)*(1+8*c) := by
    apply hj.trans
    rw [div_eq_mul_inv]
    exact mul_le_mul hlog hinv (inv_nonneg.mpr hd.le) (by linarith)
  have hcount : finiteCount p = ⌈32*c⌉₊+(⌈16*c⌉₊+1+(⌊Real.log z/d⌋₊+1)*2)+1 := by
    unfold finiteCount; rw [hn]; norm_num
    have heq : 2/(2*p.ε)=1/p.ε := by ring
    simp only [heq]; dsimp only [c,z,d]; ring_nf
  dsimp only
  have hlo := Nat.le_ceil (65536*(Real.log 2-p.ε)*c*(1+L))
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [hcount]; push_cast
  have hcL := mul_le_mul_of_nonneg_right (show 1 ≤ c from hc) hL
  have hh := mul_le_mul_of_nonneg_right hΔ (show 0 ≤ c*(1+L) by positivity)
  nlinarith only [hh,hlo,hj',hcL,hc,hL,Nat.ceil_lt_add_one (by positivity : 0 ≤ 32*c),
    Nat.ceil_lt_add_one (by positivity : 0 ≤ 16*c)]

end LongTails.Proofs.SeparableLogisticPlanarUpper
