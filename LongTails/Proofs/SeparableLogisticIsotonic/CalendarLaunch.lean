import LongTails.Proofs.SeparableLogisticIsotonic.CalendarHelper
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarMacro
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarLaunch
noncomputable section
open LogisticRenewal.Motif CalendarHelper
open scoped RealInnerProductSpace
variable {E I:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
abbrev Space (E:Type*) := WithLp 2 (E×ℝ)
def raised (w:E) (Q:ℝ):Space E:=combine w (Q/4)
def radius : Space E:=combine 0 1
def normal (U:E) (b:ℝ):Space E:=combine U b
def short (U:E) (b c:ℝ):Space E:=c⁻¹ • normal U b

lemma raised_norm (w:E) {Q:ℝ} (qp:0≤Q): ‖raised w Q‖≤‖w‖+Q/4:=by
  simpa only [raised,Real.norm_eq_abs,abs_of_nonneg (show 0≤Q/4 by positivity)] using (CalendarProduct.bounds w (Q/4)).2

lemma radius_norm: ‖(radius:Space E)‖=1:=by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [←real_inner_self_eq_norm_sq,radius,dot,inner_zero_left,Real.inner_apply];norm_num

lemma cert (U:E) {b c:ℝ} (eq:‖U‖^2+b^2=c) (cp:1≤c):
    ‖normal U b‖^2=c ∧ ‖short U b c‖≤1 ∧ ⟪normal U b,short U b c⟫=1:=by
  have p:=zero_lt_one.trans_le cp
  have sq:‖normal U b‖^2=c:=by rw [←real_inner_self_eq_norm_sq,normal,dot,real_inner_self_eq_norm_sq,Real.inner_apply,←pow_two,eq]
  refine ⟨sq,?_,?_⟩
  · rw [short,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),←div_eq_inv_mul]
    apply (div_le_one p).mpr
    nlinarith only [sq,norm_nonneg (normal U b),mul_nonneg p.le (sub_nonneg.mpr cp),p.le]
  · rw [short,real_inner_smul_right,real_inner_self_eq_norm_sq,sq,inv_mul_cancel₀ p.ne']

lemma launch (x:I→Space E) (m:I→ℝ) (w U:E) {Q b:ℝ} (qp:128≤Q) (bp:4≤b)
    (c0:‖normal U b‖≤Q) (orth:⟪U,w⟫=0) (wn:‖w‖≤Q/64)
    (hn:∀i,0≤m i) (unit:∀i,‖x i‖≤1) (weight:(∑i,m i)≤Q/64)
    (sep:∀i,⟪normal U b,x i⟫≤b) :
    let y:=correction x m Q (raised w Q)
    ‖y‖≤3/4 ∧ (∀P:E,‖P‖≤Q/64 → Q/12≤⟪raised (w+P) Q,y⟫) ∧
    ∀v:Space E,‖v-raised w Q‖≤1/32 → 1≤⟪normal U b,correction x m Q v⟫:=by
  classical
  intro y
  have q0:0<Q:=by linarith only [qp]
  let M:=∑i,m i • x i
  have Mnorm: ‖M‖≤Q/64:=by
    apply (norm_sum_le ..).trans
    apply le_trans _ weight
    apply Finset.sum_le_sum;intro i _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hn i)]
    exact mul_le_of_le_one_right (hn i) (unit i)
  have Ms:⟪normal U b,M⟫≤b*(Q/64):=by
    change ⟪normal U b,∑i,m i • x i⟫≤_
    rw [inner_sum];simp_rw [real_inner_smul_right]
    apply (Finset.sum_le_sum (fun i _=>mul_le_mul_of_nonneg_left (sep i) (hn i))).trans
    rw [←Finset.sum_mul];nlinarith only [mul_le_mul_of_nonneg_right weight (show 0≤b by linarith only [bp])]
  have w0:=raised_norm w q0.le
  constructor
  · change ‖Q⁻¹ • ((2:ℝ) • raised w Q - M)‖≤3/4
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr q0),←div_eq_inv_mul,div_le_iff₀ q0]
    have tri:=norm_sub_le ((2:ℝ) • raised w Q) M
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at tri
    linarith only [tri,Mnorm,w0,wn,q0.le]
  constructor
  · intro P ps
    have sum:‖w+P‖≤Q/32:=by linarith only [norm_add_le w P,wn,ps]
    have full:=raised_norm (w+P) q0.le
    have cross:-(Q/32*(Q/64))≤⟪w+P,w⟫:=by
      exact (neg_le_neg (mul_le_mul sum wn (norm_nonneg _) (by positivity))).trans (abs_le.mp (abs_real_inner_le_norm ..)).1
    have sup:⟪raised (w+P) Q,M⟫≤(Q/32+Q/4)*(Q/64):=
      (real_inner_le_norm ..).trans (mul_le_mul (full.trans (add_le_add_left sum _)) Mnorm (norm_nonneg _) (by positivity))
    change Q/12≤⟪raised (w+P) Q,Q⁻¹ • ((2:ℝ) • raised w Q-M)⟫
    rw [real_inner_smul_right,←div_eq_inv_mul,le_div_iff₀ q0,inner_sub_right,real_inner_smul_right,raised,raised,dot,Real.inner_apply]
    change ⟪combine (w+P) (Q/4),M⟫≤_ at sup
    nlinarith only [cross,sup,sq_nonneg Q]
  · intro v near
    have eq:⟪normal U b,y⟫=(2*(Q/4*b)-⟪normal U b,M⟫)/Q:=by
      change ⟪normal U b,Q⁻¹ • ((2:ℝ) • raised w Q-M)⟫=_
      rw [real_inner_smul_right,inner_sub_right,real_inner_smul_right,normal,raised,dot,orth,zero_add,Real.inner_apply];ring
    have first:b/3≤⟪normal U b,y⟫:=by rw [eq,le_div_iff₀ q0];nlinarith only [Ms,mul_nonneg (show 0≤b by linarith only [bp]) q0.le]
    have diff: ‖correction x m Q v-y‖≤(2/Q)*(1/32):=by
      rw [show y=correction x m Q (raised w Q) from rfl,shift x m q0];exact mul_le_mul_of_nonneg_left near (by positivity)
    have vbound:= (abs_le.mp (abs_real_inner_le_norm (normal U b) (correction x m Q v-y))).1
    rw [inner_sub_right] at vbound
    have prod:=mul_le_mul c0 diff (norm_nonneg _) q0.le
    have eq':Q*((2/Q)*(1/32))=1/16:=by field_simp;ring
    rw [eq'] at prod;linarith only [prod,vbound,first,bp]

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarLaunch
