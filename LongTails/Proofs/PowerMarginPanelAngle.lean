import LongTails.Proofs.PowerMarginPanelMeter
import LongTails.Proofs.PowerMarginPanelBudget

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Meter

variable {L δ : ℝ} {n : ℕ} (hL : 2^20 ≤ L) (hδ : 0 ≤ δ)

lemma light :
    2*(2*(setup L δ hL hδ).r/((setup L δ hL hδ).s/normer (setup L δ hL hδ).s)) ≤
      (2^20*L^8)⁻¹ := by
  have hp : 0 < L := by linarith
  have hm := (setup L δ hL hδ).spos
  have ht := (setup L δ hL hδ).small
  have hu : normer (setup L δ hL hδ).s ≤ 2 := by
    rw [normer,sqrt_le_iff]; exact ⟨by norm_num,by nlinarith⟩
  have hn := normer_pos (setup L δ hL hδ).s
  change 2*(2*(14*((2^150*L^20)⁻¹*L^2))/((2^120*L^10)⁻¹/
    normer (setup L δ hL hδ).s)) ≤ _
  field_simp
  linarith

lemma angle :
    2*(17*(setup L δ hL hδ).α) ∈ Set.Icc (exp (-(8*L))) ((2:ℝ)^(-24:ℤ)) := by
  let C := setup L δ hL hδ
  have hh : 1 ≤ L := by linarith
  have hp : 0 < L := by linarith
  have ht : exp (-(8*L)) ≤ C.s :=
    le_trans (exp_le_exp.mpr (show -(8*L) ≤ -L by linarith)) (C.hσ.trans C.hs)
  change 2*(17*(28*(C.s*L^2))) ∈ _
  constructor
  · linarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hh (n:=2)) C.spos.le,C.spos]
  · change 2*(17*(28*((2^120*L^10)⁻¹*L^2))) ≤ _
    norm_num
    field_simp
    linarith [one_le_pow₀ hh (n:=8)]

lemma ready (hk : (k:ℝ) ≤ exp L) (hd : k*(d:ℝ) ≤ exp L)
    (he : 2^20*n*exp (-L) ≤ 1)
    (hs : 2^60*L^5 ≤ k*(d:ℝ)) (hc : 2^60*L^9*n*δ^2 ≤ k*(d:ℝ)) :
    (setup L δ hL hδ).Limit k d n := by
  refine ⟨hk,hd,?_,light hL hδ,angle hL hδ,?_,hs,hc,he⟩
  · rw [exp_neg,←div_eq_mul_inv,div_le_one (exp_pos _)] at he
    change 2*(n:ℝ) ≤ exp L
    linarith [Nat.cast_nonneg (α:=ℝ) n]
  · have hp : 0 < L := by linarith
    exact (mul_inv_cancel₀ (by positivity : (2^120*L^10:ℝ) ≠ 0)).le

end Meter

end LongTails.Proofs.PowerMarginPanel
