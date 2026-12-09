import LongTails.Proofs.SeparableLogisticFiring
import Mathlib.Analysis.InnerProductSpace.Basic

open LongTails.Proofs.SeparableLogisticFiring
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticHelper

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma gram_sum (a : ℝ) (w : ι → ℝ) (i : ι) :
    ∑ j, w j*column a j i = (1+a)*w i-a*∑ j, w j := by
  have h (j : ι) : w j*column a j i = (if j=i then (1+a)*w i else 0)-a*w j := by
    by_cases he : j=i
    · subst j; simp [column]; ring
    · simp [column,he,Ne.symm he]; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp

noncomputable def make (u : E) (v : ι → E) (t : ι → ℝ) (g : ℝ) : E :=
  g • u - ∑ i, t i • v i

omit [Fintype ι] in
lemma centered_gram (a g : ℝ) (u : E) (v : ι → E) (hu : ‖u‖ = 1)
    (ho : ∀ j, ⟪u,v j⟫ = 0) (hv : ∀ j i, ⟪v j,v i⟫ = column a j i - g^2) (i j : ι) :
    ⟪g • u+v j,g • u+v i⟫ = column a j i := by
  have hor (k : ι) : ⟪v k,u⟫ = 0 := (real_inner_comm _ _).trans (ho k)
  have hu' := real_inner_self_eq_norm_sq u
  rw [hu] at hu'
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,ho,
    hor,hv,hu']
  nlinarith

lemma helper_cross (a g : ℝ) (u : E) (v : ι → E) (t : ι → ℝ) (hu : ‖u‖=1)
    (ho : ∀ j, ⟪u,v j⟫=0) (hv : ∀ j i, ⟪v j,v i⟫=column a j i-g^2) (i : ι) :
    ⟪make u v t g,g • u+v i⟫ = g^2-(1+a)*t i+(a+g^2)*(∑ j,t j) := by
  have hor (k : ι) : ⟪v k,u⟫ = 0 := (real_inner_comm _ _).trans (ho k)
  simp only [make,inner_sub_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    sum_inner,ho,hor,hv,mul_sub,
    Finset.sum_sub_distrib,← Finset.sum_mul,gram_sum]
  simp [hu]
  ring

omit [DecidableEq ι] in
lemma helper_bary (u : E) (v : ι → E) (t : ι → ℝ) (g : ℝ) (ht : ∀ j, 0 ≤ t j) :
    let q := (1+∑ j,t j)⁻¹
    0 < q ∧ (∑ j,q*t j)+q=1 ∧ (∑ j,(q*t j) • (g • u+v j))+q • make u v t g = g • u := by
  let q := (1+∑ j,t j)⁻¹
  have h : 0 < 1+∑ j,t j := by linarith [Finset.sum_nonneg (s := Finset.univ) (fun j _ => ht j)]
  have he : q*(∑ j,t j)+q=1 := by dsimp only [q]; field_simp; ring
  refine ⟨inv_pos.mpr h,by rwa [← Finset.mul_sum],?_⟩
  change (∑ j,(q*t j) • (g • u+v j))+q • make u v t g = _
  simp only [make,smul_add,smul_sub,Finset.sum_add_distrib,← Finset.sum_smul,
    Finset.smul_sum,smul_smul]
  rw [show (∑ j,q*t j*g) = q*(∑ j,t j)*g by rw [← Finset.sum_mul,← Finset.mul_sum]]
  rw [show q*(∑ j,t j)*g = (1-q)*g by linarith only [congrArg (fun z : ℝ => z*g) he]]
  module

omit [DecidableEq ι] in
lemma mean_helper_score (u : E) (v : ι → E) (t : ι → ℝ) (g : ℝ) (hu : ‖u‖=1)
    (ho : ∀ j, ⟪u,v j⟫=0) :
    let h := make u v t g
    ⟪(∑ j : ι,(g • u+v j))+h,h⟫ =
      ((Fintype.card ι : ℝ)+1)*g^2 + ∑ j,(1-t j)*⟪v j,h⟫ := by
  let h := make u v t g
  have huh : ⟪u,h⟫ = g := by
    simp [h,make,inner_sub_right,real_inner_smul_right,inner_sum,ho,hu]
  change ⟪(∑ j : ι,(g • u+v j))+h,h⟫ = _
  rw [inner_add_left,sum_inner]
  conv_lhs => rhs; lhs; unfold h make
  rw [inner_sub_left,sum_inner]
  simp only [inner_add_left,real_inner_smul_left,huh,Finset.sum_add_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,sub_mul,Finset.sum_sub_distrib,one_mul]
  ring

end LongTails.Proofs.SeparableLogisticHelper
