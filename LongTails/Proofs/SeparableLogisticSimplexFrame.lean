import LongTails.Proofs.SeparableLogisticHelper

open LongTails.Proofs.SeparableLogisticFiring
open LongTails.Proofs.SeparableLogisticHelper
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticSimplexFrame

variable {n r : ℕ}

noncomputable def base (i : Fin n) : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1

lemma base_inner (i j : Fin n) : ⟪base i,base j⟫ = if i=j then 1 else 0 := by
  by_cases h : i=j <;> simp [base,EuclideanSpace.inner_single_left, h]

noncomputable def tangent (e : Fin r ↪ Fin n) (a b : ℝ) (i : Fin r) : EuclideanSpace ℝ (Fin n) :=
  a • base (e i) + b • ∑ j,base (e j)

lemma base_ones (e : Fin r ↪ Fin n) (i : Fin r) :
    ⟪base (e i),∑ j,base (e j)⟫ = 1 := by
  simp [inner_sum,base_inner,e.injective.eq_iff]

lemma ones_norm (e : Fin r ↪ Fin n) :
    ⟪∑ j,base (e j),∑ j,base (e j)⟫ = (r : ℝ) := by
  rw [sum_inner]; simp only [base_ones,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]

lemma tangent_gram (e : Fin r ↪ Fin n) (a b : ℝ) (i j : Fin r) :
    ⟪tangent e a b j,tangent e a b i⟫ = (if i=j then a^2 else 0)+2*a*b+r*b^2 := by
  have hother : ⟪∑ k,base (e k),base (e i)⟫ = 1 := (real_inner_comm _ _).trans (base_ones e i)
  simp only [tangent,inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    base_ones,hother,ones_norm,base_inner,e.injective.eq_iff]
  by_cases h : i=j
  · subst i; simp; ring
  · simp [h,Ne.symm h]; ring

lemma coordinate_frame (e : Fin r ↪ Fin n) (k : Fin n) (hk : ∀ j, e j≠k)
    {g a s : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hs : s=1-((r : ℝ)-1)*a)
    (hd : 0 ≤ s-r*g^2) :
    ∃ (u : EuclideanSpace ℝ (Fin n)) (v : Fin r → EuclideanSpace ℝ (Fin n)),
      ‖u‖=1 ∧ (∀ i, ⟪u,v i⟫=0) ∧ (∀ j i, ⟪v j,v i⟫=column a j i-g^2) := by
  let A := Real.sqrt (1+a)
  let b := (Real.sqrt (s-r*g^2)-A)/(r : ℝ)
  have hr' : (r : ℝ)≠0 := by exact_mod_cast hr.ne'
  have hA : A^2=1+a := Real.sq_sqrt (by linarith)
  have hsum : 2*A*b+(r : ℝ)*b^2 = -(a+g^2) := by
    have hb : b*r = Real.sqrt (s-r*g^2)-A := div_mul_cancel₀ _ hr'
    have hsq := Real.sq_sqrt hd
    have hsq' := congrArg (fun z : ℝ => (A+z)^2) hb
    have hh : (A+b*r)^2=s-r*g^2 := by rw [hb,add_sub_cancel]; exact hsq
    apply mul_right_cancel₀ hr'
    nlinarith only [hh,hA,hs]
  refine ⟨base k,tangent e A b,by simp [base],?_,?_⟩
  · intro i
    simp [tangent,inner_add_right,real_inner_smul_right,inner_sum,base_inner,
      fun j => Ne.symm (hk j)]
  · intro j i
    rw [tangent_gram]
    by_cases h : i=j
    · subst i; simp [column,hA]; linarith
    · simp [column,h]; linarith

end LongTails.Proofs.SeparableLogisticSimplexFrame
