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

namespace LongTails.Proofs.SeparableLogisticRepeatedData

variable {m : ℕ} {p : Params} {ι : Type} [Fintype ι] [DecidableEq ι]

noncomputable def normalized (index : (ι ⊕ Fin m) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    (i : Fin p.n) : Point p := Sum.elim y (fun _ => h) (index.symm i)

noncomputable def data (index : (ι ⊕ Fin m) ≃ Fin p.n) (y : ι → Point p) (h : Point p) (R : ℝ) :
    Data p := ⟨fun i => R • normalized index y h i,fun _ => true⟩

omit [Fintype ι] [DecidableEq ι] in
lemma signed_row (index : (ι ⊕ Fin m) ≃ Fin p.n) (y : ι → Point p) (h : Point p) (R : ℝ)
    (i : Fin p.n) : signed (data index y h R) i = R • normalized index y h i := by
  simp [data,signed]

omit [DecidableEq ι] in
lemma sum_rows (index : (ι ⊕ Fin m) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
    {M : Type*} [AddCommMonoid M] (f : Point p → M) :
    ∑ i,f (normalized index y h i) = (∑ j,f (y j))+m • f h := by
  rw [← index.sum_comp (fun i => f (normalized index y h i))]
  simp [normalized,Fintype.sum_sum_type]

omit [Fintype ι] [DecidableEq ι] in
lemma exact_radius (index : (ι ⊕ Fin m) ≃ Fin p.n) (y : ι → Point p) (h : Point p)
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
lemma exact_margin (index : (ι ⊕ Fin m) ≃ Fin p.n) (k : Fin m) (u : Point p) (v : ι → Point p) (t : ι → ℝ)
    (R g : ℝ) (hR : 0 ≤ R) (hg : 0 ≤ g) (hu : ‖u‖=1) (ho : ∀ i, ⟪u,v i⟫=0) (ht : ∀ i,0 ≤ t i) :
    margin (data index (fun i => g • u+v i) (make u v t g) R) = R*g := by
  let y := fun i => g • u+v i
  let h := make u v t g
  let D := data index y h R
  let c := (1+∑ i,t i)⁻¹
  let q : ι ⊕ Fin m → ℝ := Sum.elim (fun i => c*t i) (fun j => if j=k then c else 0)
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
    | inr j =>
      by_cases he : j=k
      · simpa [q,he] using (show 0≤c from hc.le)
      · simp [q,he]
  · simpa [q,c,Fintype.sum_sum_type] using hq
  · change (∑ i,q i • signed (data index y h R) (index i))=(R*g) • u
    simp only [signed_row,normalized,Equiv.symm_apply_apply]
    rw [Fintype.sum_sum_type]
    simp only [q,Sum.elim_inl,Sum.elim_inr,ite_smul,zero_smul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
    calc
      _ = R • ((∑ j,(c*t j) • y j)+c • h) := by simp [smul_add,Finset.smul_sum,smul_smul,mul_comm]
      _ = _ := by rw [show (∑ j,(c*t j) • y j)+c • h = g • u from hb,smul_smul]

end LongTails.Proofs.SeparableLogisticRepeatedData
