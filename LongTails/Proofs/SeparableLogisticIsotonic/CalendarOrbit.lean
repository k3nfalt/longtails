import LongTails.Proofs.SeparableLogisticIsotonic.CalendarLaunch
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarOrbit
noncomputable section
open SeparableLogisticPhysicalInverse SeparableLogisticSecants CalendarHelper SeparableLogisticPeriodicResponse
open scoped RealInnerProductSpace
variable {I E:Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (x:I→E) (m:I→ℝ) (w:E) (j:I) {A p Q:ℝ}

lemma tails (hm:∀i,0<m i) (unit:∀i,‖x i‖≤1) (total:(∑i,m i)≤Q)
    (cold:∀i,i≠j→A≤⟪w,x i⟫) (hot:grad x m w j=p) :
    (∑i∈Finset.univ.erase j,curvature x m w i)≤Q*Real.exp (-A) ∧
      ‖forward x m w-(w+p • x j)‖≤Q*Real.exp (-A):=by
  have gp(i):0≤grad x m w i:=mul_nonneg (hm i).le (Real.sigmoid_nonneg _)
  have g: (∑i∈Finset.univ.erase j,grad x m w i)≤Q*Real.exp (-A):=by
    calc
      _ ≤ ∑i∈Finset.univ.erase j,m i*Real.exp (-A):=by
        apply Finset.sum_le_sum;intro i hi
        apply mul_le_mul_of_nonneg_left _ (hm i).le
        exact (sigmoid_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg (cold i (Finset.mem_erase.mp hi).1)))
      _ ≤ (∑i,m i*Real.exp (-A)):=Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..) (fun i _ _=>mul_nonneg (hm i).le (Real.exp_nonneg _))
      _ ≤ _:=by rw [←Finset.sum_mul];exact mul_le_mul_of_nonneg_right total (Real.exp_nonneg _)
  constructor
  · apply le_trans _ g
    apply Finset.sum_le_sum;intro i _
    change m i*(Real.sigmoid _*(1-Real.sigmoid _))≤m i*Real.sigmoid _
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (sub_le_self _ (Real.sigmoid_nonneg _))) (hm i).le
  · have eq:forward x m w-(w+p • x j)=∑i∈Finset.univ.erase j,grad x m w i • x i:=by
      unfold forward
      rw [←Finset.sum_erase_add (s:=Finset.univ) (f:=fun i=>grad x m w i • x i) (Finset.mem_univ j),hot];abel
    rw [eq];apply (norm_sum_le ..).trans
    apply le_trans _ g
    apply Finset.sum_le_sum;intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (gp i)]
    exact mul_le_of_le_one_right (gp i) (unit i)

omit [Fintype I] [DecidableEq I] in
lemma hot (proj:0≤⟪w,x j⟫) (response:grad x m w j=p) (large:2048≤p) (size:1/8≤‖x j‖):
    16≤curvature x m w j*‖x j‖^2:=by
  have low:=Real.sigmoid_monotone (neg_nonpos.mpr proj)
  rw [Real.sigmoid_zero] at low
  have eq:curvature x m w j=p*(1-Real.sigmoid (-⟪w,x j⟫)):=by rw [←response];unfold curvature grad SeparableLogisticSecants.slope;ring
  rw [eq]
  have fee:1/2≤1-Real.sigmoid (-⟪w,x j⟫):=by linarith only [low]
  have b:=mul_le_mul large fee (by norm_num) (by linarith only [large])
  nlinarith only [mul_le_mul b (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤1/8) size 2) (by norm_num) (mul_nonneg (by linarith only [large]) (by linarith only [fee]))]

omit [Fintype I] [DecidableEq I] in
lemma near (v:E) (dist:‖v-w‖≤1/32) (unit:‖x j‖≤1):
    Real.sigmoid (-⟪w,x j⟫)/2 ≤ Real.sigmoid (-⟪v,x j⟫):=by
  have diff:|-⟪v,x j⟫-(-⟪w,x j⟫)|≤1/32:=by
    rw [show -⟪v,x j⟫-(-⟪w,x j⟫)= -⟪v-w,x j⟫ by rw [inner_sub_left];ring,abs_neg]
    exact (abs_real_inner_le_norm ..).trans ((mul_le_of_le_one_right (norm_nonneg _) unit).trans dist)
  have rel:=(relative (Real.sigmoid_pos _) (Real.sigmoid_pos _) ((log_change _ _).2.trans diff)).1
  have half:1/2≤Real.exp (-(1/32)):=by linarith only [Real.add_one_le_exp (-(1/32):ℝ)]
  nlinarith only [rel,mul_le_mul_of_nonneg_right half (Real.sigmoid_nonneg (-⟪w,x j⟫))]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarOrbit
