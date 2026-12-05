import LongTails.Proofs.SeparableLogisticIsotonic.CalendarWidths
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
noncomputable section
open CalendarPrice CalendarWindow CentralUnits LogisticRenewal.Thermal
open LongTails.Algorithms.SeparableLogisticContactStep
variable {n C ε z:ℝ} (X:Window n C ε z)
local notation "t" => Real.exp (z/100)
local notation "h" => scale n C ε
local notation "q" => root h z
local notation "V" => ((z^8)^3*q^2)
local notation "s" => (z^3210)
local notation "θ" => (h*z^4868)

include X in
lemma resources :
    256*(z^3200*V+2)≤n ∧ 65536*s*(z^3200)^2*V^4≤θ ∧
    8*Real.log (16+θ+z^3200*V^4)≤s/z^3200 ∧ θ*ε*n≤1 ∧ (∀P:ℝ,0≤P→P≤2*z^4→n*P≤θ) ∧ 1024≤θ:=by
  have z1:1≤z:=by linarith only [X.large]
  have zp:=zero_lt_one.trans_le z1
  have tp:0<t:=Real.exp_pos _
  have cp:0<C:=by linarith only [X.floor,X.large]
  obtain ⟨raw,ql,qh,t1,q1,_,_⟩:=roots X
  obtain ⟨nt,nh,hcap,accuracy,_⟩:=bounds X.log X.large X.pop X.acc X.left X.right X.floor X.top
  have q0:=zero_lt_one.trans_le q1
  have hp:=X.pop.trans_le nh
  have mono {k:ℕ} (le:k≤2000000):z^k≤t:=le_monomial z1 (explicit_threshold X.large) le
  have p1(k:ℕ):1≤z^k:=one_le_pow₀ z1
  have t100:t^79≤n:=by rw [nt]; exact pow_le_pow_right₀ t1.le (by decide:79≤100)
  have tz:z≤t:=by simpa only [pow_one] using mono (k:=1) (by decide)
  have t768:768≤t:=by linarith only [tz,X.large]
  have zcap:z^3200*V≤t^77:=by
    have bound:=mul_le_mul (mono (k:=3224) (by decide)) (pow_le_pow_left₀ q0.le qh 2) (sq_nonneg q) tp.le
    convert bound using 1 <;> ring
  have slots:256*(z^3200*V+2)≤n:=by
    have t77:1≤t^77:=one_le_pow₀ t1.le
    have t78:=mul_le_mul_of_nonneg_right t768 (pow_nonneg tp.le 77)
    have t79:=pow_le_pow_right₀ t1.le (by decide:78≤79)
    nlinarith only [zcap,t77,t78,t79,t100]
  have prices:65536*s*(z^3200)^2*V^4≤θ:=by
    apply le_trans _ (congrArg (fun e:ℝ=>e*z^4868) raw).le
    have z2:65536≤z^2:=by nlinarith only [pow_le_pow_left₀ (by norm_num:(0:ℝ)≤256) (by linarith only [X.large]:256≤z) 2]
    have coin:=mul_le_mul_of_nonneg_right z2 (mul_nonneg (pow_nonneg zp.le 9706) (pow_nonneg q0.le 8))
    convert coin using 1 <;> ring
  have hlow:q^8≤h:=le_trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (p1 4840) (pow_nonneg q0.le 8)) raw.le
  have cut:θ≤t^303:=by
    convert mul_le_mul hcap (mono (k:=4868) (by decide)) (pow_nonneg zp.le 4868) (pow_nonneg tp.le 302) using 1;ring
  have wcap:z^3200*V^4≤t^303:=by
    have gross:=mul_le_mul (mono (k:=3296) (by decide)) (hlow.trans hcap) (pow_nonneg q0.le 8) tp.le
    convert gross using 1 <;> ring
  have whole:16+θ+z^3200*V^4≤t^304:=by
    have b:=mul_le_mul_of_nonneg_right (show 18≤t by linarith only [t768]) (pow_nonneg tp.le 303)
    nlinarith only [cut,wcap,b,one_le_pow₀ (n:=303) t1.le]
  have log:=Real.log_le_log (show 0<16+θ+z^3200*V^4 by positivity) whole
  rw [Real.log_pow,Real.log_exp] at log;push_cast at log
  have heat:8*Real.log (16+θ+z^3200*V^4)≤s/z^3200:=by
    rw [show s/z^3200=z^10 by rw [show 3210=10+3200 by decide,pow_add,mul_div_cancel_right₀ _ (pow_ne_zero _ zp.ne')]]
    have z2:=pow_le_pow_right₀ z1 (by decide:2≤10)
    nlinarith only [log,z2,mul_le_mul_of_nonneg_right (show 25≤z by linarith only [X.large]) zp.le]
  have work:θ*ε*n≤1:=by
    have bound: z^4868≤t^40:=(mono (by decide)).trans (by simpa only [pow_one] using pow_le_pow_right₀ t1.le (by decide:1≤40))
    nlinarith only [accuracy,mul_le_mul_of_nonneg_right bound (mul_nonneg (mul_pos hp X.acc).le X.pop.le)]
  have base(P:ℝ)(pn:0≤P)(cap:P≤2*z^4):n*P≤θ:=by
    apply mul_le_mul nh _ pn hp.le
    have z5:=pow_le_pow_right₀ z1 (by decide:5≤4868)
    nlinarith only [cap,z5,mul_le_mul_of_nonneg_right (show 2≤z by linarith only [X.large]) (pow_nonneg zp.le 4)]
  have popbig:1024≤n:=by have l:=Real.log_le_sub_one_of_pos X.pop;rw [←X.log] at l;linarith only [l,X.large]
  exact ⟨slots,prices,heat,work,base,by nlinarith only [popbig,nh,mul_le_mul_of_nonneg_left (p1 4868) hp.le]⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarNumbers
