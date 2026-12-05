import LongTails.Proofs.SeparableLogisticIsotonic.CalendarMacro
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
noncomputable section
open LogisticRenewal.Motif CalendarProduct
open scoped RealInnerProductSpace
variable {I J E F:Type*} [Fintype I] [Fintype J] [DecidableEq J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]

structure Shape (A:Trace I E) (V w K l u:ℝ) : Prop where
  lower : w≤progress A A.length
  upper : progress A A.length≤K*w
  minDose : ∀i,1≤A.dose i
  maxDose : ∀i,A.dose i≤K*w
  used : ∀i,∃k<A.length,A.event k=i
  rows : (Fintype.card I:ℝ)≤K*V
  norm : ∀i,l≤‖A.row i‖ ∧ ‖A.row i‖≤u
  price : ‖A.axis‖^2≤K
  heat : 1/K≤A.gap
  slack : (progress A A.length)^2≤K*A.slack
  bias : ∀i, -(K*(w/V))≤A.threshold i ∧ A.threshold i≤0
  reads : Calibration A (K*Real.sqrt V)

variable (A:Trace I E) (B:Trace J F) {V w K l u r:ℝ} (a:Shape A V w K l u) (b:Shape B V w K l u)
local notation "S" => progress A A.length
local notation "G" => (1/K^6)
local notation "L" => (64*r*S)

include a b in
omit [DecidableEq J] in
lemma roomOfShape (k64:64≤K) (r1:1≤r) (rk:r≤K) (w1:1≤w) :
    ∃v:0<L,Room A (scale B v) G G:=by
  have k1:1≤K:=by linarith only [k64]
  have kp:=zero_lt_one.trans_le k1
  have s1:=w1.trans a.lower
  have sp:=zero_lt_one.trans_le s1
  have rp:=zero_lt_one.trans_le r1
  have vp:0<L:=by positivity
  refine ⟨vp,makeRoom A _ (by positivity) ?_ (fun i=>(a.bias i).2) ?_ ?_ ?_ ?_⟩
  · exact (one_div_le_one_div_of_le kp (by simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤6))).trans a.heat
  · change 2*G≤L*B.gap
    have large:2≤L:=by nlinarith only [mul_le_mul r1 s1 zero_le_one rp.le]
    have g:G≤1/K:=one_div_le_one_div_of_le kp (by simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤6))
    exact (mul_le_mul_of_nonneg_left (g.trans b.heat) (by norm_num : (0:ℝ)≤2)).trans
      (mul_le_mul_of_nonneg_right large ((one_div_pos.mpr kp).le.trans b.heat))
  · intro j
    change 2*G*(L*B.dose j)+G*S≤A.slack
    have dose':B.dose j≤K*S:=(b.maxDose j).trans (mul_le_mul_of_nonneg_left a.lower kp.le)
    have term:r*B.dose j≤K^2*S:=by
      convert mul_le_mul rk dose' (B.positive j).le kp.le using 1;ring
    apply le_of_mul_le_mul_left (a:=K) _ kp
    apply le_trans _ a.slack
    rw [show K*(2*G*(L*B.dose j)+G*S)=((128*(r*B.dose j)+1)*S)/K^5 by field_simp;ring,
      div_le_iff₀ (pow_pos kp _)]
    have pow:129*K^2≤K^5:=by
      have b1:129≤K^3:=by nlinarith only [k64,show K≤K^3 by simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤3),
        mul_le_mul_of_nonneg_right k64 (sq_nonneg K),pow_le_pow_left₀ (by norm_num:(0:ℝ)≤64) k64 2]
      simpa only [show K^5=K^3*K^2 by ring] using mul_le_mul_of_nonneg_right b1 (sq_nonneg K)
    have one:1≤K^2*S:=one_le_mul_of_one_le_of_one_le (one_le_pow₀ k1) s1
    nlinarith only [mul_le_mul_of_nonneg_right term sp.le,mul_le_mul_of_nonneg_right one sp.le,mul_le_mul_of_nonneg_right pow (sq_nonneg S)]
  · intro j
    change 2*S<L*B.dose j
    have one:=mul_le_mul r1 (b.minDose j) zero_le_one rp.le
    nlinarith only [mul_le_mul_of_nonneg_right one sp.le,sp]
  · intro j
    change G*‖A.axis‖^2≤L*B.dose j
    have g:G≤1/K:=one_div_le_one_div_of_le kp (by simpa only [pow_one] using pow_le_pow_right₀ k1 (by decide:1≤6))
    have low:1≤L*B.dose j:=by
      have m:=mul_le_mul r1 s1 zero_le_one rp.le
      have d:=mul_le_mul_of_nonneg_right m (B.positive j).le
      nlinarith only [d,b.minDose j]
    apply le_trans _ low
    calc
      _ ≤ (1/K)*K := mul_le_mul g a.price (sq_nonneg _) (one_div_pos.mpr kp).le
      _ = 1:=one_div_mul_cancel kp.ne'

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarTrace
