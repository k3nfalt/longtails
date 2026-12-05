import LongTails.Proofs.SeparableLogisticSimplexPath
import LongTails.Proofs.SeparableLogisticInstances
import LongTails.Proofs.SeparableLogisticNormalization

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticExecution
open LongTails.Proofs.SeparableLogisticNormalization
open LongTails.Proofs.SeparableLogisticInstances
open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticHelper
open LongTails.Proofs.SeparableLogisticSimplexPath
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticActiveData

variable {p : Params} {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def normalized (index : (ι ⊕ Unit) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (i : Fin p.n) : Point p := Sum.elim y (fun _ => h) (index.symm i)

noncomputable def data (index : (ι ⊕ Unit) ≃ Fin p.n) (y : ι → Point p) (h : Point p) (R : ℝ) :
    Data p := ⟨fun i => R • normalized index y h i,fun _ => true⟩

omit [Fintype ι] [DecidableEq ι] in
lemma signed_row (index : (ι ⊕ Unit) ≃ Fin p.n) (y : ι → Point p) (h : Point p) (R : ℝ)
    (i : Fin p.n) : signed (data index y h R) i = R • normalized index y h i := by
  simp [data,signed]

omit [DecidableEq ι] in
lemma sum_rows (index : (ι ⊕ Unit) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    {M : Type*} [AddCommMonoid M] (f : Point p → M) :
    ∑ i,f (normalized index y h i) = (∑ j,f (y j))+f h := by
  rw [← index.sum_comp (fun i => f (normalized index y h i))]
  simp [normalized,Fintype.sum_sum_type]

omit [Fintype ι] [DecidableEq ι] in
lemma exact_radius (index : (ι ⊕ Unit) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (R : ℝ) (hR : 0 ≤ R) (hh : ‖h‖ ≤ 1) (hy : ∀ j, ‖y j‖=1) (j : ι) :
    radius (data index y h R)=R := by
  refine radius_of_witness _ ?_ (index (Sum.inl j)) ?_
  · intro i
    obtain ⟨k,rfl⟩ := index.surjective i
    cases k with
    | inl i => simp [data,normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,hy]
    | inr k => simpa [data,normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR]
        using (mul_le_mul_of_nonneg_left hh hR)
  · simp [data,normalized,norm_smul,Real.norm_eq_abs,abs_of_nonneg hR,hy]

omit [DecidableEq ι] in
lemma exact_margin (index : (ι ⊕ Unit) ≃ Fin p.n) (u : Point p) (v : ι → Point p) (t : ι → ℝ)
    (R g : ℝ) (hR : 0 ≤ R) (hg : 0 ≤ g) (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (ht : ∀ i,0 ≤ t i) :
    margin (data index (fun i => g • u+v i) (make u v t g) R) = R*g := by
  let y := fun i => g • u+v i
  let h := make u v t g
  let D := data index y h R
  let c := (1+∑ i,t i)⁻¹
  let q : ι ⊕ Unit → ℝ := Sum.elim (fun i => c*t i) (fun _ => c)
  obtain ⟨hc,hq,hb⟩ := helper_bary u v t g ht
  have hh : ⟪u,h⟫=g := by simp [h,make,inner_sub_right,inner_sum,real_inner_smul_right,hu,ho]
  apply margin_of_barycenter D u index q (mul_nonneg hR hg) hu
  · intro i
    obtain ⟨j,rfl⟩ := index.surjective i
    rw [show signed D (index j) = _ from signed_row index y h R (index j),real_inner_smul_right]
    cases j with
    | inl j => simp [normalized,y,inner_add_right,real_inner_smul_right,hu,ho]
    | inr j => simp [normalized,hh]
  · intro i
    cases i with
    | inl i => exact mul_nonneg hc.le (ht i)
    | inr i => exact hc.le
  · simpa [q,c,Fintype.sum_sum_type] using hq
  · change (∑ i,q i • signed (data index y h R) (index i))=(R*g) • u
    simp only [signed_row,normalized,Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]
    simp only [q,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
    calc
      _ = R • ((∑ j,(c*t j) • y j)+c • h) := by simp [smul_add,Finset.smul_sum,smul_smul,mul_comm]
      _ = _ := by rw [show (∑ j,(c*t j) • y j)+c • h = g • u from hb,smul_smul]

omit [DecidableEq ι] in
lemma normalized_path (index : (ι ⊕ Unit) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (B : ℝ) (t : ℕ) :
    point (normalized index y h) B (t+1) = path y h B t := by
  induction t with
  | zero =>
    simp only [point,path,inner_zero_left,mul_zero,neg_zero,Real.sigmoid_zero,zero_add]
    rw [sum_rows index y h (fun z => (2:ℝ)⁻¹ • z)]
    simp [smul_add,Finset.smul_sum]
  | succ t ih =>
    change point _ _ (t+1)+(∑ i,Real.sigmoid (-(B*⟪point _ _ (t+1),normalized index y h i⟫)) •
      normalized index y h i) = _
    rw [ih,sum_rows index y h (fun z => Real.sigmoid (-(B*⟪path y h B t,z⟫)) • z)]
    simp only [path,add_assoc]

lemma sigmoid_le_loss (s : ℝ) : Real.sigmoid (-s) ≤ Real.log (1+Real.exp (-s)) := by
  have h : 0 < 1+Real.exp (-s) := by positivity
  have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hh
  have he : Real.sigmoid (-s) = 1-(1+Real.exp (-s))⁻¹ := by
    rw [Real.sigmoid_neg,Real.sigmoid_def]
  linarith

lemma row_loss (D : Data p) (w : Point p) (i : Fin p.n) :
    Real.sigmoid (-⟪w,signed D i⟫)/(p.n : ℝ) ≤ loss D w := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (sigmoid_le_loss _).trans
  exact Finset.single_le_sum (f := fun j => Real.log (1+Real.exp (-⟪w,signed D j⟫))) (fun j _ => Real.log_nonneg (by linarith [Real.exp_pos (-⟪w,signed D j⟫)]))
    (Finset.mem_univ i)

end LongTails.Proofs.SeparableLogisticActiveData
