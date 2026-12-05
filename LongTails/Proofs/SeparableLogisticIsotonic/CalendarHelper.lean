import LongTails.Proofs.SeparableLogisticIsotonic.CalendarTracking
import LongTails.Proofs.SeparableLogisticPeriodicResponse

namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarHelper
noncomputable section
open SeparableLogisticPhysicalInverse SeparableLogisticSecants CalendarTracking
open scoped RealInnerProductSpace
open Metric
variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def correction (x:I→E) (m:I→ℝ) (Q:ℝ) (v:E) := Q⁻¹ • ((2:ℝ) • v - ∑i,m i • x i)

def rows (x:I→E) (m:I→ℝ) (Q:ℝ) (v:E) : Option I → E := fun i=>i.elim (correction x m Q v) x

def weights (m:I→ℝ) (Q:ℝ) : Option I → ℝ := fun i=>i.elim Q m

omit [DecidableEq I] in
lemma starts (x:I→E) (m:I→ℝ) {Q:ℝ} (qp:0<Q) (v:E) :
    forward (rows x m Q v) (weights m Q) 0=v := by
  unfold forward grad
  simp only [inner_zero_left,neg_zero,Real.sigmoid_zero,zero_add,Fintype.sum_option,rows,weights,Option.elim_none,Option.elim_some]
  have sum:(∑i,(m i*(2:ℝ)⁻¹) • x i)=(2:ℝ)⁻¹ • ∑i,m i • x i:=by
    rw [Finset.smul_sum];simp only [smul_smul,mul_comm]
  rw [sum,correction,smul_smul]
  have co:(Q*(2:ℝ)⁻¹)*Q⁻¹=2⁻¹:=by field_simp
  rw [co,smul_sub,smul_smul]
  norm_num

omit [DecidableEq I] in
lemma continuous_rows (x:I→E) (m:I→ℝ) (Q:ℝ) (i:Option I) :
    Continuous (fun v:E=>rows x m Q v i):=by
  cases i with
  | none => simp only [rows,Option.elim_none,correction];fun_prop
  | some i => exact continuous_const

omit [DecidableEq I] in
lemma shift (x:I→E) (m:I→ℝ) {Q:ℝ} (qp:0<Q) (u v:E) :
    ‖correction x m Q v-correction x m Q u‖=(2/Q)*‖v-u‖ := by
  unfold correction
  rw [←smul_sub,sub_sub_sub_cancel_right,←smul_sub,smul_smul,norm_smul,Real.norm_eq_abs,
    abs_of_pos (mul_pos (inv_pos.mpr qp) (by norm_num))]
  ring

omit [DecidableEq I] in
lemma advance (x:I→E) (m:I→ℝ) (Q:ℝ) (v w:E) :
    forward (rows x m Q v) (weights m Q) w=forward x m w+
      (Q*Real.sigmoid (-⟪w,correction x m Q v⟫)) • correction x m Q v := by
  simp only [forward,grad,Fintype.sum_option,rows,weights,Option.elim_some,Option.elim_none]
  abel

lemma dormant (x:I→E) (m:I→ℝ) (Q:ℝ) (v w:E) (j:I) :
    (∑i∈Finset.univ.erase (some j),curvature (rows x m Q v) (weights m Q) w i) =
      (∑i∈Finset.univ.erase j,curvature x m w i)+Q*slope (-⟪w,correction x m Q v⟫) := by
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ _),Finset.sum_erase_eq_sub (Finset.mem_univ _),Fintype.sum_option]
  change Q*slope (-⟪w,correction x m Q v⟫)+(∑i,curvature x m w i)-curvature x m w j=_;ring

lemma calibrated [FiniteDimensional ℝ E] (x:I→E) (m:I→ℝ) (Q:ℝ) (T:ℕ) (o:ℕ→E) (j:ℕ→I)
    {δ b A K:ℝ} (dp:0≤δ) (bp:0≤b) (qp:0<Q) (hm:∀i,0<m i) (unit:∀i,‖x i‖≤1)
    (small:64*(T+1:ℝ)*δ≤1) (flat:64*(T+1:ℝ)*b≤1)
    (launch:‖correction x m Q (o 0)‖+(2/Q)*(2*T*δ)≤1)
    (support:∀k<T,A+‖o k‖*((2/Q)*(2*T*δ))≤⟪o k,correction x m Q (o 0)⟫)
    (tail:Q*Real.exp (-A)≤K)
    (hot:∀k<T,16≤curvature x m (o k) (j k)*‖x (j k)‖^2)
    (cold:∀k<T,(∑i∈Finset.univ.erase (j k),curvature x m (o k) i)+K≤b)
    (err:∀k<T,‖forward x m (o k)-o (k+1)‖+K≤δ) :
    ∃ v:E, ‖v-o 0‖≤2*T*δ ∧ ‖correction x m Q v‖≤1 ∧
      ∀ k≤T,‖(forward (rows x m Q v) (weights m Q))^[k+1] 0-o k‖≤2*((T-k:ℕ):ℝ)*δ := by
  let B:=closedBall (o 0) (2*T*δ)
  have rad(v:B):‖(v:E)-o 0‖≤2*T*δ:=by
    have a:dist (v:E) (o 0)≤2*T*δ:=v.property
    simpa only [dist_eq_norm] using a
  have coef:0≤2/Q:=div_nonneg (by norm_num) qp.le
  have dif(v:B):‖correction x m Q v-correction x m Q (o 0)‖≤(2/Q)*(2*T*δ):=by
    rw [shift x m qp];exact mul_le_mul_of_nonneg_left (rad v) coef
  have cu(v:B):‖correction x m Q v‖≤1:=by
    have tri:=norm_sub_le (correction x m Q v-correction x m Q (o 0)) (-(correction x m Q (o 0)))
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at tri
    linarith only [dif v,tri,launch]
  have aux(v:B)(k:ℕ)(hk:k<T):Q*Real.sigmoid (-⟪o k,correction x m Q v⟫)≤K:=by
    have low:=abs_real_inner_le_norm (o k) (correction x m Q v-correction x m Q (o 0))
    rw [inner_sub_right] at low
    have minus:-((‖o k‖)*‖correction x m Q v-correction x m Q (o 0)‖)≤⟪o k,correction x m Q v⟫-⟪o k,correction x m Q (o 0)⟫:= (abs_le.mp low).1
    have support':A≤⟪o k,correction x m Q v⟫:=by
      linarith only [minus,support k hk,mul_le_mul_of_nonneg_left (dif v) (norm_nonneg (o k))]
    exact (mul_le_mul_of_nonneg_left ((SeparableLogisticPeriodicResponse.sigmoid_exp _).trans (Real.exp_le_exp.mpr (neg_le_neg support'))) qp.le).trans tail
  obtain ⟨v,safe⟩:=fromZero T o dp bp small flat (fun v=>rows x m Q v.val) (weights m Q) (fun k=>some (j k))
    (fun i=>(continuous_rows x m Q i).comp continuous_subtype_val)
    (fun i=>by cases i with | none=>exact qp | some i=>exact hm i)
    (fun v i=>by cases i with | none=>exact cu v | some i=>exact unit i)
    (fun v=>starts x m qp v.val) (fun _ k hk=>hot k hk) (fun v k hk=>by
      rw [dormant]
      apply le_trans _ (cold k hk);apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (Real.sigmoid_nonneg _) (by linarith only [Real.sigmoid_nonneg (-⟪o k,correction x m Q v.val⟫)])) qp.le).trans (aux v k hk))
    (fun v k hk=>by
      rw [advance,add_sub_right_comm]
      apply (norm_add_le ..).trans
      apply le_trans _ (err k hk)
      apply add_le_add_right
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg qp.le (Real.sigmoid_nonneg _))]
      exact (mul_le_of_le_one_right (mul_nonneg qp.le (Real.sigmoid_nonneg _)) (cu v)).trans (aux v k hk))
  exact ⟨v.val,rad v,cu v,safe⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarHelper
