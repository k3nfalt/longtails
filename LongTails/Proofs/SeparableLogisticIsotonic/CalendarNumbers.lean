import LongTails.Proofs.SeparableLogisticIsotonic.CalendarPrice
import LongTails.Proofs.SeparableLogisticIsotonic.CalendarSplit
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
noncomputable section
open CalendarPrice CalendarWindow CentralUnits CutTree LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep

def root (h z:ℝ):=Real.sqrt (Real.sqrt (Real.sqrt (h/z^4840)))

structure Window (n C ε z:ℝ) : Prop where
  large : 10000000000≤z
  log : z=Real.log n
  pop : 0<n
  acc : 0<ε
  left : 3*z≤ -Real.log ε
  right : -Real.log ε≤6*z
  floor : 2147483648*z≤C
  top : C≤2*z^4

variable {n C ε z:ℝ} (W:Window n C ε z)
local notation "t" => Real.exp (z/100)
local notation "h" => scale n C ε
local notation "q" => root h z
local notation "J" => levels z

include W in
lemma roots :
    (q^8*z^4840=h) ∧ t^12≤q ∧ q≤t^38 ∧ 1<t ∧ 1≤q ∧
    (∀k:ℕ,(k:ℝ)≤z/100 → (2:ℝ)^k*(131072*h*C)<(2:ℝ)^J) ∧ t^400≤(2:ℝ)^J :=by
  have z1:1≤z:=by linarith only [W.large]
  have zp:=zero_lt_one.trans_le z1
  have t1:1<t:=Real.one_lt_exp_iff.mpr (by positivity)
  have mono {k:ℕ} (hk:k≤2000000):z^k≤t:=le_monomial z1 (explicit_threshold W.large) hk
  have L:=bounds W.log W.large W.pop W.acc W.left W.right W.floor W.top
  have hp:=W.pop.trans_le L.2.1
  have q0:0≤q:=Real.sqrt_nonneg _
  have ze:0<z^4840:=pow_pos zp _
  have raw:q^8=h/z^4840:=by
    dsimp only [root];rw [show (8:ℕ)=2*(2*2) by decide,pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),pow_mul,Real.sq_sqrt (Real.sqrt_nonneg _),Real.sq_sqrt (div_nonneg hp.le ze.le)]
  have prod: q^8*z^4840=h:=(eq_div_iff ze.ne').mp raw
  have low:t^99≤q^8:=by
    apply le_of_mul_le_mul_right (a:=t) _ (Real.exp_pos _)
    have step:=mul_le_mul_of_nonneg_left (mono (k:=4840) (by decide)) (pow_nonneg q0 8)
    have nlow:t^100≤h:=L.1 ▸ L.2.1
    nlinarith only [step,prod,nlow]
  have qlo:t^12≤q:=by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) q0
    rw [←pow_mul];exact (pow_le_pow_right₀ t1.le (by decide :12*8≤99)).trans low
  have qhi:q≤t^38:=by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (pow_nonneg (Real.exp_pos _).le 38)
    rw [←pow_mul];apply le_trans (b:=h)
    · apply le_trans _ prod.le;simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ z1 (n:=4840)) (pow_nonneg q0 8)
    · exact L.2.2.1.trans (pow_le_pow_right₀ t1.le (by decide:302≤38*8))
  have jl:6*z≤(J:ℝ):=(index z1).1
  have top:t^400≤(2:ℝ)^J:=by
    rw [←Real.exp_nat_mul,←Real.exp_log (by norm_num : (0:ℝ)<2),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    push_cast
    have two:2/3≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
    nlinarith only [mul_le_mul jl two (by norm_num) (Nat.cast_nonneg (α:=ℝ) J),zp.le]
  have cp:0<C:=by linarith only [W.floor,W.large]
  have ca:131072*C≤t:=by
    have c5:131072*C≤z^5:=by nlinarith only [W.top,mul_le_mul_of_nonneg_right (show 262144≤z by linarith only [W.large]) (pow_nonneg zp.le 4)]
    exact c5.trans (mono (k:=5) (by decide))
  refine ⟨prod,qlo,qhi,t1,(one_le_pow₀ t1.le).trans qlo,?_,top⟩
  intro k hk
  have dd:(2:ℝ)^k≤t:=by
    rw [←Real.exp_log (by norm_num:(0:ℝ)<2),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith only [hk,mul_le_mul_of_nonneg_left (by linarith only [Real.log_two_lt_d9]:Real.log 2≤1) (Nat.cast_nonneg (α:=ℝ) k)]
  have sz: (2:ℝ)^k*(131072*h*C)≤t^304:=by
    have all:=mul_le_mul (mul_le_mul dd ca (by positivity) (Real.exp_pos _).le) L.2.2.1 hp.le (by positivity)
    nlinarith only [all,show t*t*(t^302)=t^304 by ring]
  exact sz.trans_lt ((pow_lt_pow_right₀ t1 (by decide :304<400)).trans_le top)

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
