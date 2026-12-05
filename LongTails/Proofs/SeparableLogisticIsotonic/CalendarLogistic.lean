import LongTails.Proofs.SeparableLogisticIsotonic.CalendarJacobian

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarLogistic
noncomputable section
open CalendarJacobian SeparableLogisticPhysicalInverse SeparableLogisticRankInverse SeparableLogisticSecants
open scoped RealInnerProductSpace
variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def jacobian (x : I → E) (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hx : ∀ i, ‖x i‖≤1) (o : E) (j : I) {b : ℝ}
    (hot : 16≤curvature x m o j * ‖x j‖^2)
    (cold : (∑i∈Finset.univ.erase j,curvature x m o i)≤b) :
    Local (forward x m) o b := by
  have positive i : 0<curvature x m o i := mul_pos (hm i) (SeparableLogisticSecants.positive _)
  let r:=‖x j‖
  have rp:0<r:=by
    by_contra! non
    have zero:r=0:=le_antisymm non (norm_nonneg _)
    change 16≤_*r^2 at hot
    rw [zero] at hot;norm_num at hot
  let e:=r⁻¹ • x j
  have unit:‖e‖=1:=by rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr rp)];exact inv_mul_cancel₀ rp.ne'
  have restore:r • e=x j:=by rw [smul_smul,mul_inv_cancel₀ rp.ne',one_smul]
  refine ⟨e,unit,_,hot,?_⟩
  intro u v hu hv
  have close (w:E) (hw:‖w‖≤1/8) (i:I) : |-⟪o+w,x i⟫-(-⟪o,x i⟫)|≤1/8 := by
    rw [inner_add_left,show -(⟪o,x i⟫+⟪w,x i⟫)-(-⟪o,x i⟫)= -⟪w,x i⟫ by ring,abs_neg]
    exact (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg w) (hx i)).trans hw)
  choose a he lo hi using fun i=>local_secant (hm i) (close u hu i) (close v hv i)
  have eq i:grad x m (o+u) i-grad x m (o+v) i= -(a i*⟪u-v,x i⟫):=by
    rw [grad,grad,←mul_sub,he i,inner_sub_left,inner_add_left,inner_add_left];ring
  let z:=u-v
  let R:=∑i∈Finset.univ.erase j,(a i*⟪z,x i⟫) • x i
  have ident:=decompose x m o u v a j (a j) eq
  change rank (x j) (a j) z-_=(_ • _)+R at ident
  simp only [sub_self,zero_mul,zero_smul,zero_add] at ident
  have normal:rank (x j) (a j) z=rank e (a j*r^2) z:=by
    unfold rank
    conv_lhs => rw [←restore,real_inner_smul_right,smul_smul]
    congr 2;ring
  have an i:0≤a i:=(mul_nonneg (by norm_num : (0:ℝ)≤7/8) (positive i).le).trans (lo i)
  have residual:‖R‖≤2*b*‖z‖:=by
    have upper:=Finset.sum_le_sum (s:=Finset.univ.erase j) (fun i _=>hi i)
    change (∑i∈Finset.univ.erase j,a i)≤∑i∈Finset.univ.erase j,(8/7)*curvature x m o i at upper
    rw [←Finset.mul_sum] at upper
    have hn:0≤b:=(Finset.sum_nonneg (fun i _=>(positive i).le)).trans cold
    calc
      _ ≤ ∑i∈Finset.univ.erase j,‖(a i*⟪z,x i⟫) • x i‖ := norm_sum_le ..
      _ ≤ (∑i∈Finset.univ.erase j,a i)*‖z‖ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum;intro i _
        rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (an i)]
        have val:= (abs_real_inner_le_norm z (x i)).trans (mul_le_of_le_one_right (norm_nonneg z) (hx i))
        exact (mul_le_of_le_one_right (mul_nonneg (an i) (abs_nonneg _)) (hx i)).trans (mul_le_mul_of_nonneg_left val (an i))
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [upper,cold,hn]) (norm_nonneg _)
  refine ⟨a j*r^2,R,?_,?_,residual,?_⟩
  · simpa only [←mul_assoc,curvature] using mul_le_mul_of_nonneg_right (lo j) (sq_nonneg r)
  · simpa only [←mul_assoc,curvature] using mul_le_mul_of_nonneg_right (hi j) (sq_nonneg r)
  · rw [←normal,←ident];abel

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarLogistic
