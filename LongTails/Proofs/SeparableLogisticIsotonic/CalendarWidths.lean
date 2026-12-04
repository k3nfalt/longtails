import LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
noncomputable section
open CalendarPrice CentralUnits CutTree LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep
variable {n C ε z:ℝ} (X:Window n C ε z)
local notation "t" => Real.exp (z/100)
local notation "h" => scale n C ε
local notation "q" => root h z
local notation "J" => levels z
local notation "K" => (z^8)
local notation "c" => donor z C

include X in
lemma widths :
    64*C≤K ∧ 8*((⌈C⌉₊:ℝ)+1)*((J:ℝ)+2)^2≤K ∧
    max ((K*q)^4) (C*(K*q)^2)<(2:ℝ)^(J+1) ∧ max (q^8) (C*q^4)<(2:ℝ)^(J+1) ∧
    6*((C+1)*(K^3*q^2))≤(2:ℝ)^J :=by
  obtain ⟨_,_,qh,t1,_,_,top⟩:=roots X
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have tp:=zero_lt_one.trans t1
  have cp:= (sq_pos_of_pos zp).trans_le X.floor
  have q0:0≤q:=Real.sqrt_nonneg _
  have Kp:=pow_pos zp 8
  have J2:(J:ℝ)+2≤8*z:=by linarith only [(index z1).2,X.large]
  have J0:0≤(J:ℝ)+2:=by positivity
  have z4:1≤z^4:=one_le_pow₀ z1
  have cc: (⌈C⌉₊:ℝ)+1≤4*z^4:=by linarith only [Nat.ceil_lt_add_one cp.le,X.top,z4]
  have z5:=pow_le_pow_right₀ z1 (by decide:5≤8)
  have z8:4096*z^6≤z^8:=by
    nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num:(0:ℝ)≤64) (by linarith only [X.large]:64≤z) 2) (pow_nonneg zp.le 6)]
  have ck:64*C≤K:=by nlinarith only [X.top,z5,mul_le_mul_of_nonneg_right (show 128≤z by linarith only [X.large]) (pow_nonneg zp.le 4)]
  have count:=mul_le_mul cc (pow_le_pow_left₀ J0 J2 2) (sq_nonneg _) (mul_nonneg (by norm_num) (pow_nonneg zp.le 4))
  have kt:K≤t:=le_monomial z1 (explicit_threshold X.large) (by decide)
  have ct:C≤t:=le_trans (by linarith only [ck,cp] : C≤K) kt
  have larger:t^400<(2:ℝ)^(J+1):=top.trans_lt (pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self J))
  have lead:(K*q)^4≤t^156:=by
    convert pow_le_pow_left₀ (mul_nonneg Kp.le q0) (mul_le_mul kt qh q0 tp.le) 4 using 1;ring
  have mix:C*(K*q)^2≤t^79:=by
    convert mul_le_mul ct (pow_le_pow_left₀ (mul_nonneg Kp.le q0) (mul_le_mul kt qh q0 tp.le) 2) (sq_nonneg _) tp.le using 1;ring
  have tail:q^8≤t^304:=by simpa only [←pow_mul] using pow_le_pow_left₀ q0 qh 8
  have cut:C*q^4≤t^153:=by convert mul_le_mul ct (pow_le_pow_left₀ q0 qh 4) (pow_nonneg q0 4) tp.le using 1;ring
  have six:6*(C+1)≤t:=by linarith only [ct,kt,ck,cp, show 1≤C from (one_le_pow₀ z1).trans X.floor]
  have slots:6*((C+1)*(K^3*q^2))≤t^80:=by
    have prod:=mul_le_mul six (mul_le_mul (pow_le_pow_left₀ Kp.le kt 3) (pow_le_pow_left₀ q0 qh 2) (sq_nonneg _) (pow_nonneg tp.le 3)) (mul_nonneg (pow_nonneg Kp.le 3) (sq_nonneg q)) tp.le
    nlinarith only [prod,show t*(t^3*(t^38)^2)=t^80 by ring]
  exact ⟨ck,by nlinarith only [count,z8,mul_nonneg (sq_nonneg z) (pow_nonneg zp.le 4)],(max_le (lead.trans (pow_le_pow_right₀ t1.le (by decide))) (mix.trans (pow_le_pow_right₀ t1.le (by decide)))).trans_lt larger,
    (max_le (tail.trans (pow_le_pow_right₀ t1.le (by decide))) (cut.trans (pow_le_pow_right₀ t1.le (by decide)))).trans_lt larger,
    slots.trans ((pow_le_pow_right₀ t1.le (by decide)).trans top)⟩

include X in
lemma heavy :8*K^11*q^7<W (q^8) c:=by
  obtain ⟨_,ql,qh,t1,q1,_,_⟩:=roots X
  obtain ⟨_,lo,_,_,_⟩:=reserve X.large X.floor
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have tp:=zero_lt_one.trans t1
  have qp:=zero_lt_one.trans_le q1
  have lq:=Real.log_le_log qp qh
  rw [Real.log_pow,Real.log_exp] at lq;push_cast at lq
  have lg:4096*Real.log (q^8)+4≤c:=by
    rw [Real.log_pow];push_cast
    nlinarith only [lq,lo,X.floor,mul_nonneg zp.le (show 0≤z-30000 by linarith only [X.large]),X.large]
  have strong:=CrossoverSize.ruler_power (one_le_pow₀ q1) lg
  change (q^8)^10≤(2048:ℝ)^10*(W (q^8) c)^11 at strong
  have scalar: (2048:ℝ)^10*(8*K^11)^11≤q:=by
    have cmp:8*K^11≤z^89:=by nlinarith only [mul_le_mul_of_nonneg_right (show 8≤z by linarith only [X.large]) (pow_nonneg zp.le 88),show K^11=z^88 by ring]
    calc
      _ ≤ z^10*(z^89)^11:=mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith only [X.large]:2048≤z) 10) (pow_le_pow_left₀ (by positivity) cmp 11) (by positivity) (by positivity)
      _ = z^989:=by ring
      _ ≤ t:=le_monomial z1 (explicit_threshold X.large) (by decide)
      _ ≤ _:= le_trans (by simpa only [pow_one] using pow_le_pow_right₀ t1.le (by decide:1≤12)) ql
  have big:1<q:=(one_lt_pow₀ t1 (by decide: (12:ℕ)≠0)).trans_le ql
  by_contra! weak
  have wa:=pow_le_pow_left₀ (Nat.cast_nonneg (envelope (q^8) c)) weak 11
  have bound:q^80≤q^78:=by
    calc
      _ = (q^8)^10:=by ring
      _ ≤ _:=strong
      _ ≤ 2048^10*(8*K^11*q^7)^11:=mul_le_mul_of_nonneg_left wa (by positivity)
      _ = (2048^10*(8*K^11)^11)*q^77:=by ring
      _ ≤ q*q^77:=mul_le_mul_of_nonneg_right scalar (pow_nonneg qp.le 77)
      _ = _:=by ring
  exact (pow_lt_pow_right₀ big (by decide:78<80)).not_ge bound

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
