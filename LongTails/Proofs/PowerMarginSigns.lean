import LongTails.Proofs.PowerMarginHash
import Mathlib.Analysis.LocallyConvex.Separation

open Finset Real
open scoped RealInnerProductSpace BigOperators
open OracleTemplate.MatrixGeneralizedZO

namespace LongTails.Proofs.PowerMarginSigns

open PowerMarginHash

abbrev Bits (d : ℕ) := Fin d → Bool

variable {d : ℕ}

lemma lower (x : Space d) : ‖x‖ ≤ 20 * 𝔼 s : Bits d, |⟪x,signVec s⟫| := by
  by_cases hx : x = 0
  · simp [hx]
  have ht := norm_pos_iff.mpr hx
  have he (s : Bits d) :
      ‖x‖/4 * (1 - if |⟪x,signVec s⟫| ≤ 2*(‖x‖/8) then (1:ℝ) else 0) ≤
        |⟪x,signVec s⟫| := by
    split
    · rw [sub_self,mul_zero]; exact abs_nonneg _
    linarith
  have hh := expect_le_expect (s:=univ) (fun s _ => he s)
  rw [← mul_expect,expect_sub_distrib,Fintype.expect_const] at hh
  have hl := PowerMarginHash.small (x:=x) (h:=‖x‖/8) (by positivity) (by linarith)
  linarith only [hh,mul_le_mul_of_nonneg_left hl ht.le]

noncomputable def decode (d : ℕ) : (Bits d → ℝ) →ₗ[ℝ] Space d where
  toFun a := (Fintype.card (Bits d) : ℝ)⁻¹ • ∑ s, a s • signVec s
  map_add' a b := by simp only [Pi.add_apply,add_smul,sum_add_distrib,smul_add]
  map_smul' c a := by simp only [Pi.smul_apply,smul_assoc,← Finset.smul_sum,RingHom.id_apply]
                      rw [smul_comm]

lemma inner_decode (v : Space d) (a : Bits d → ℝ) :
    ⟪v,decode d a⟫ = 𝔼 s : Bits d, a s * ⟪v,signVec s⟫ := by
  simp only [decode,LinearMap.coe_mk,AddHom.coe_mk,real_inner_smul_right,inner_sum,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul]

lemma contraction (a : Bits d → ℝ) :
    ‖decode d a‖^2 ≤ 𝔼 s, (a s)^2 := by
  let v := decode d a
  have he (s : Bits d) : 2*(a s * ⟪v,signVec s⟫) ≤ (a s)^2 + ⟪v,signVec s⟫^2 := by
    nlinarith [sq_nonneg (a s - ⟪v,signVec s⟫)]
  have hh := expect_le_expect (s:=univ) (fun s _ => he s)
  rw [←mul_expect,← inner_decode,expect_add_distrib,expect_inner_vec_sq] at hh
  unfold v at hh
  rw [real_inner_self_eq_norm_sq] at hh
  linarith only [hh]

lemma encode (x : Space d) : ∃ a : Bits d → ℝ, decode d a = x ∧ ∀ s, |a s| ≤ 20*‖x‖ := by
  let C := Metric.closedBall (0 : Bits d → ℝ) (20*‖x‖)
  have hc : Convex ℝ C := convex_closedBall _ _
  have hi : IsCompact C := isCompact_closedBall _ _
  suffices x ∈ (decode d) '' C by
    obtain ⟨a,ha,he⟩ := this
    refine ⟨a,he,fun s => ?_⟩
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm a s).trans (by simpa [C] using ha)
  by_contra hx
  obtain ⟨f,b,hb,hf⟩ := geometric_hahn_banach_closed_point
    (hc.linear_image (decode d)) (hi.image (decode d).continuous_of_finiteDimensional).isClosed hx
  obtain ⟨v,hv⟩ := (InnerProductSpace.toDual ℝ (Space d)).surjective f
  let a (s : Bits d) := if 0 ≤ ⟪v,signVec s⟫ then 20*‖x‖ else -(20*‖x‖)
  have ha : a ∈ C := by
    rw [show C = Metric.closedBall _ _ from rfl,Metric.mem_closedBall,dist_zero_right,
      pi_norm_le_iff_of_nonneg (by positivity)]
    intro s
    unfold a
    split <;> simp
  have h := (hb _ (Set.mem_image_of_mem (decode d) ha)).trans hf
  rw [← hv,InnerProductSpace.toDual_apply_apply,InnerProductSpace.toDual_apply_apply,
    inner_decode] at h
  have he (s : Bits d) : a s * ⟪v,signVec s⟫ = 20*‖x‖*|⟪v,signVec s⟫| := by
    unfold a
    split
    · rename_i ht; rw [abs_of_nonneg ht]
    rename_i ht; rw [abs_of_neg (not_le.mp ht),neg_mul,mul_neg]
  simp_rw [he,← mul_expect] at h
  have hl := mul_le_mul_of_nonneg_right (lower v) (norm_nonneg x)
  linarith only [h,hl,real_inner_le_norm v x]

end LongTails.Proofs.PowerMarginSigns
