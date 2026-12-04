import LongTails.Proofs.SeparableLogisticPeriodicGram
import LongTails.Proofs.SeparableLogisticPeriodicLaunch

namespace LongTails.Proofs.SeparableLogisticPeriodicHelper

open scoped RealInnerProductSpace

variable {J ι:Type*} [Fintype J] [Fintype ι]

abbrev Space (J:Type*) := EuclideanSpace ℝ (Option (Option J))

noncomputable def addAxes (w:EuclideanSpace ℝ J) (s t:ℝ) : Space J :=
  SeparableLogisticPeriodicGram.lift t (SeparableLogisticPeriodicGram.lift s w)

lemma dot (v w:EuclideanSpace ℝ J) (s t k l:ℝ) :
    ⟪addAxes v s t,addAxes w k l⟫=⟪v,w⟫+s*k+t*l := by
  simp [addAxes,SeparableLogisticPeriodicGram.lift,EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct,Fintype.sum_option,mul_comm,add_comm,add_left_comm]

noncomputable def core (m:ι→ℝ) (B k g:ℝ) (x:ι→EuclideanSpace ℝ J) (U w:EuclideanSpace ℝ J) :=
  k⁻¹ • ((2/B) • w-(∑i,m i • x i)-g^2 • U)

lemma core_dot (m:ι→ℝ) (B k g:ℝ) (x:ι→EuclideanSpace ℝ J) (U w:EuclideanSpace ℝ J)
    (one:∀i,⟪U,x i⟫=1) (i:ι) :
    ⟪core m B k g x U w,x i⟫=SeparableLogisticPeriodicLaunch.helper m B k g (fun j l=>⟪x j,x l⟫)
      (fun j=>⟪w,x j⟫) i := by
  simp only [core,SeparableLogisticPeriodicLaunch.helper,real_inner_smul_left,inner_sub_left,sum_inner,one,mul_one]
  ring

lemma core_axis (m:ι→ℝ) (B k g:ℝ) (x:ι→EuclideanSpace ℝ J) (U w:EuclideanSpace ℝ J)
    (one:∀i,⟪U,x i⟫=1) :
    ⟪U,core m B k g x U w⟫=((2/B)*⟪U,w⟫-(∑i,m i)-g^2*‖U‖^2)/k := by
  simp only [core,real_inner_smul_right,inner_sub_right,inner_sum,one,mul_one,real_inner_self_eq_norm_sq]
  ring

lemma core_norm (m:ι→ℝ) {B k g:ℝ} (bp:0<B) (kp:0<k) (mn:∀i,0≤m i)
    (x:ι→EuclideanSpace ℝ J) (xn:∀i,‖x i‖≤1) (U w:EuclideanSpace ℝ J) :
    ‖core m B k g x U w‖≤((2/B)*‖w‖+(∑i,m i)+g^2*‖U‖)/k := by
  have agg:‖∑i,m i • x i‖≤∑i,m i := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mn i)]
    simpa using mul_le_mul_of_nonneg_left (xn i) (mn i)
  rw [core,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr kp)]
  conv_rhs => rw [div_eq_inv_mul]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr kp.le)
  have h1:=norm_sub_le ((2/B) • w-(∑i,m i • x i)) (g^2 • U)
  have h2:=norm_sub_le ((2/B) • w) (∑i,m i • x i)
  have aw:‖(2/B) • w‖=(2/B)*‖w‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos (by norm_num) bp)]
  have au:‖g^2 • U‖=g^2*‖U‖:=by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg g)]
  rw [aw] at h2
  rw [au] at h1
  linarith only [h1,h2,agg]

noncomputable def axis (U:EuclideanSpace ℝ J) (g z:ℝ) := g • addAxes U z 0

noncomputable def rows (x:ι→EuclideanSpace ℝ J) (t:EuclideanSpace ℝ J) (α β:ℝ) :
    Option ι→Space J
  | none=>addAxes t α β
  | some i=>addAxes (x i) 0 0

omit [Fintype ι] in
lemma geometry (x:ι→EuclideanSpace ℝ J) (U t:EuclideanSpace ℝ J) {g z α β:ℝ}
    (unit:g^2*(‖U‖^2+z^2)=1) (wv:∀i,⟪U,x i⟫=1)
    (matchAxis:⟪U,t⟫+z*α=1) (matchNorm:‖t‖^2+α^2+β^2=1) :
    ‖axis U g z‖=1 ∧ (∀i,⟪axis U g z,rows x t α β i⟫=g) ∧
    ‖rows x t α β none‖=1 ∧
    (∀i j,⟪rows x t α β (some i),rows x t α β (some j)⟫=⟪x i,x j⟫) ∧
    ∀i,⟪rows x t α β none,rows x t α β (some i)⟫=⟪t,x i⟫ := by
  have square:‖axis U g z‖^2=1 := by
    rw [←real_inner_self_eq_norm_sq,axis,real_inner_smul_left,real_inner_smul_right,dot,real_inner_self_eq_norm_sq]
    nlinarith only [unit]
  have hs:‖rows x t α β none‖^2=1 := by
    change ‖addAxes t α β‖^2=1
    rw [←real_inner_self_eq_norm_sq,dot,real_inner_self_eq_norm_sq];nlinarith only [matchNorm]
  refine ⟨by nlinarith only [square,norm_nonneg (axis U g z)],?_,by nlinarith only [hs,norm_nonneg (rows x t α β none)],?_,?_⟩
  · rintro (_|i)
    · simp only [rows,axis,real_inner_smul_left,dot,zero_mul,add_zero,matchAxis,mul_one]
    · simp [rows,axis,real_inner_smul_left,dot,wv]
  · intro i j;simp [rows,dot]
  · intro i;simp [rows,dot]

lemma choose_axes (U t:EuclideanSpace ℝ J) {c g:ℝ} (cost:16+‖U‖^2≤c) (cg:g^2*c=1)
    (small:‖t‖≤1/2) (projection:|⟪U,t⟫|≤1) :
    ∃z α β:ℝ,4≤z ∧ |α|≤1/2 ∧ 1/2≤β ∧
      g^2*(‖U‖^2+z^2)=1 ∧ ⟪U,t⟫+z*α=1 ∧ ‖t‖^2+α^2+β^2=1 := by
  let z:=Real.sqrt (c-‖U‖^2)
  have zz:z^2=c-‖U‖^2:=Real.sq_sqrt (by linarith only [cost])
  have zp:0≤z:=Real.sqrt_nonneg _
  have zl:4≤z:=by nlinarith only [zz,zp,cost]
  let α:=(1-⟪U,t⟫)/z
  have zn:0<z:=by linarith
  have ab:|α|≤1/2 := by
    rw [show |α|=|1-⟪U,t⟫|/z by simp [α,abs_div,abs_of_pos zn],div_le_iff₀ zn]
    have b:=abs_sub 1 ⟪U,t⟫
    rw [abs_one] at b;linarith only [b,projection,zl]
  have sqt:=mul_self_le_mul_self (norm_nonneg t) small
  have sqa:=mul_self_le_mul_self (abs_nonneg α) ab
  have rem:1/2≤1-‖t‖^2-α^2:=by nlinarith only [sqt,sqa,sq_abs α]
  let β:=Real.sqrt (1-‖t‖^2-α^2)
  have bb:β^2=1-‖t‖^2-α^2:=Real.sq_sqrt (by linarith)
  have bn:0≤β:=Real.sqrt_nonneg _
  refine ⟨z,α,β,zl,ab,by nlinarith only [bb,bn,rem],?_,?_,by linarith only [bb]⟩
  · rw [zz];linear_combination cg
  · dsimp only [α];field_simp;ring

end LongTails.Proofs.SeparableLogisticPeriodicHelper
