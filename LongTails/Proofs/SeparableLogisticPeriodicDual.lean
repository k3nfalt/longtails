import LongTails.Proofs.SeparableLogisticPeriodicHelper

namespace LongTails.Proofs.SeparableLogisticPeriodicDual

open scoped RealInnerProductSpace
open SeparableLogisticPeriodicHelper SeparableLogisticPeriodicGram

variable {J ι:Type*} [Fintype J] [Fintype ι] [DecidableEq ι]

noncomputable def ext (w U t:EuclideanSpace ℝ J) (z α β:ℝ) :=
  let s:= -⟪w,U⟫/z
  addAxes w s (-(⟪w,t⟫+s*α)/β)

lemma ext_dot (w U t:EuclideanSpace ℝ J) {g z α β:ℝ} (zp:0<z) (bp:0<β) (v:EuclideanSpace ℝ J) :
    ⟪ext w U t z α β,axis U g z⟫=0 ∧
    ⟪ext w U t z α β,addAxes t α β⟫=0 ∧
    ⟪ext w U t z α β,addAxes v 0 0⟫=⟪w,v⟫ := by
  simp only [ext,axis,real_inner_smul_right,dot,mul_zero,add_zero]
  field_simp;ring_nf;simp

lemma norm_axes (w:EuclideanSpace ℝ J) (k l:ℝ) : ‖addAxes w k l‖≤‖w‖+|k|+|l| := by
  have s:‖addAxes w k l‖^2=‖w‖^2+k*k+l*l:=by rw [←real_inner_self_eq_norm_sq,dot,real_inner_self_eq_norm_sq]
  nlinarith only [s,mul_nonneg (norm_nonneg w) (abs_nonneg k),mul_nonneg (norm_nonneg w) (abs_nonneg l),
    mul_nonneg (abs_nonneg k) (abs_nonneg l),sq_abs k,sq_abs l,norm_nonneg w,abs_nonneg k,abs_nonneg l]

lemma ext_norm (w U t:EuclideanSpace ℝ J) {z α β:ℝ} (zp:1≤z) (bp:1/2≤β) (tn:‖t‖≤1) (ab:|α|≤1) :
    ‖ext w U t z α β‖≤4*‖w‖*(1+‖U‖) := by
  let s:= -⟪w,U⟫/z
  have sp:|s|≤‖w‖*‖U‖ := by
    rw [show |s|=|⟪w,U⟫|/z by simp [s,abs_div,abs_of_pos (show 0<z by linarith)],div_le_iff₀ (by linarith)]
    nlinarith only [abs_real_inner_le_norm w U,mul_le_mul_of_nonneg_left zp (mul_nonneg (norm_nonneg w) (norm_nonneg U))]
  have sp':|s*α|≤‖w‖*‖U‖ := by rw [abs_mul];exact (mul_le_mul sp ab (abs_nonneg α) (mul_nonneg (norm_nonneg w) (norm_nonneg U))).trans_eq (mul_one _)
  have wd:|⟪w,t⟫|≤‖w‖:=(abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left tn (norm_nonneg w)).trans_eq (mul_one _))
  have tp:|-(⟪w,t⟫+s*α)/β|≤2*(‖w‖+‖w‖*‖U‖) := by
    rw [abs_div,abs_neg,abs_of_pos (show 0<β by linarith),div_le_iff₀ (by linarith)]
    nlinarith only [abs_add_le ⟪w,t⟫ (s*α),wd,sp',mul_le_mul_of_nonneg_right bp (show 0≤2*(‖w‖+‖w‖*‖U‖) by positivity)]
  have total:=norm_axes w s (-(⟪w,t⟫+s*α)/β)
  change ‖addAxes w s _‖≤_
  nlinarith only [total,tp,sp,norm_nonneg w,mul_nonneg (norm_nonneg w) (norm_nonneg U)]

omit [Fintype ι] in
lemma certificate (x w:ι→EuclideanSpace ℝ J) (U t:EuclideanSpace ℝ J) {g z α β D:ℝ}
    (zp:1≤z) (bp:1/2≤β) (tn:‖t‖≤1) (ab:|α|≤1) (dn:0≤D) (wn:∀i,‖w i‖≤D)
    (dual:∀i j,⟪w i,x j⟫=if i=j then 1 else 0) :
    ∃d:Option ι→Space J,(∀i,‖d i‖≤4*(1+D)*(1+‖U‖)) ∧
      ∀i j,⟪d i,rows x t α β j-g • axis U g z⟫=if i=j then 1 else 0 := by
  let h:=addAxes (0:EuclideanSpace ℝ J) 0 (1/β)
  let d:=fun i:Option ι=>i.elim h (fun j=>ext (w j) U t z α β)
  have βp:0<β:=by linarith
  have βbound:|1/β|≤2:=by rw [abs_of_pos (by positivity),div_le_iff₀ βp];linarith
  refine ⟨d,?_,?_⟩
  · rintro (_|i)
    · have hh:=norm_axes (0:EuclideanSpace ℝ J) 0 (1/β)
      simp only [norm_zero,abs_zero,zero_add] at hh
      change ‖addAxes _ _ _‖≤_
      nlinarith only [hh,βbound,dn,norm_nonneg U,mul_nonneg dn (norm_nonneg U)]
    · apply (ext_norm (w i) U t zp bp tn ab).trans
      nlinarith only [wn i,mul_le_mul_of_nonneg_right (wn i) (norm_nonneg U),norm_nonneg U]
  · rintro (_|i) (_|j)
    · simp [d,h,rows,axis,dot,inner_sub_right,real_inner_smul_right,βp.ne']
    · simp [d,h,rows,axis,dot,inner_sub_right,real_inner_smul_right]
    · have v:=ext_dot (w i) U t (g:=g) (α:=α) (by linarith : 0<z) βp (x i)
      simpa only [d,Option.elim,rows,inner_sub_right,real_inner_smul_right,v.1,mul_zero,sub_zero,ite_false,reduceCtorEq] using v.2.1
    · have v:=ext_dot (w i) U t (g:=g) (α:=α) (by linarith : 0<z) βp (x j)
      simp only [d,Option.elim,rows,inner_sub_right,real_inner_smul_right,v.1,mul_zero,sub_zero,Option.some.injEq]
      rw [v.2.2,dual]

end LongTails.Proofs.SeparableLogisticPeriodicDual
