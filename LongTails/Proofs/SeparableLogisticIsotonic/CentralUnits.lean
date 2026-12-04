import LongTails.Proofs.SeparableLogisticIsotonic.CentralBand
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits

open LongTails.Algorithms.SeparableLogisticContactStep


open Filter

lemma eventually_large (degree:ℕ) (threshold:ℝ) :
    ∀ᶠ z:ℝ in atTop,threshold≤z ∧ z^degree≤Real.exp (z/100) := by
  have h:=(isLittleO_pow_exp_pos_mul_atTop degree (b:=(1:ℝ)/100) (by norm_num)).bound (c:=1) zero_lt_one
  filter_upwards [eventually_ge_atTop threshold,eventually_ge_atTop (0:ℝ),h] with z hl hz h
  refine ⟨hl,?_⟩
  simpa only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hz _),abs_of_pos (Real.exp_pos _),one_mul,one_div_mul_eq_div] using h

lemma explicit_threshold {z:ℝ} (large:10000000000≤z) : z^2000000≤Real.exp (z/100) := by
  have zp:0<z:=by linarith
  have d:0<(10000000000:ℝ):=by norm_num
  have logd:Real.log (10000000000:ℝ)≤34:=by
    have h:=Real.log_le_log d (show (10000000000:ℝ)≤2^34 by norm_num)
    rw [Real.log_pow] at h;push_cast at h
    linarith only [h,Real.log_two_lt_d9]
  have l:=Real.log_le_sub_one_of_pos (div_pos zp d)
  rw [Real.log_div zp.ne' d.ne'] at l
  have scalar:2000000*Real.log z≤z/100:=by linarith only [l,logd,large]
  apply (Real.log_le_log_iff (pow_pos zp 2000000) (Real.exp_pos _)).mp
  rw [Real.log_pow,Real.log_exp];exact scalar

lemma exp_pow (z:ℝ) (k:ℕ) : (Real.exp (z/100))^k=Real.exp ((k:ℝ)*z/100) := by
  rw [←Real.exp_nat_mul];congr 1;ring

lemma scale {z n h ε:ℝ} (ez:z=Real.log n) (np:0<n) (hp:0<h) (ep:0<ε)
    (lo:6/5*z≤Real.log h) (hi:Real.log h≤19/10*z) (tail:Real.log (h*ε*n)≤-(z/8)) (zp:0≤z) :
    let t:=Real.exp (z/100)
    n=t^100 ∧ t^120≤h ∧ h≤t^190 ∧ (h*ε*n)*t^12≤1 := by
  intro t
  have e(k:ℕ): t^k=Real.exp ((k:ℝ)*z/100):=exp_pow z k
  refine ⟨?_,?_,?_,?_⟩
  · rw [e,ez];norm_num [Real.exp_log np]
  · rw [e,←Real.exp_log hp];apply Real.exp_le_exp.mpr;push_cast;linarith only [lo]
  · rw [e,←Real.exp_log hp];apply Real.exp_le_exp.mpr;push_cast;linarith only [hi]
  · rw [e,←Real.exp_log (mul_pos (mul_pos hp ep) np),←Real.exp_add,Real.exp_le_one_iff];push_cast;linarith only [tail,zp]

lemma le_monomial {z t:ℝ} (z1:1≤z) (big:z^2000000≤t) {k:ℕ} (bound:k≤2000000) :
    z^k≤t:=(pow_le_pow_right₀ z1 bound).trans big

lemma scales {z n C ε:ℝ} (eq:z=Real.log n) (large:100000000≤z) (floor:z^2≤2*C)
    (price:C≤2*z^2) (powbound:z^2000000≤Real.exp (z/100))
    (np:0<n) (ep:0<ε) (left:5*z≤2*(-Real.log ε)) (right:2*(-Real.log ε)≤7*z) :
    let H:=LongTails.Algorithms.SeparableLogisticContactStep.scale n C ε
    let t:=Real.exp (z/100)
    4096*Real.log (131072*H)+4≤C ∧
    (n=t^100 ∧ t^120≤H ∧ H≤t^190 ∧ H*ε*n*t^12≤1) ∧
    (n=t^100 ∧ t^120≤H*z^11 ∧ H*z^11≤t^190 ∧ H*z^11*ε*n*t^12≤1) := by
  intro H t
  have z1:1≤z:=by linarith
  have c1:1≤C:=by nlinarith only [floor,large,sq_nonneg (z-1)]
  have base:1≤n:=(Real.log_nonneg_iff np).mp (by rw [←eq];linarith)
  have c_le:C≤t:=price.trans ((show 2*z^2≤z^3 by nlinarith only [mul_nonneg (show 0≤z-2 by linarith) (sq_nonneg z)]).trans (le_monomial z1 powbound (by decide)))
  have cl:Real.log C≤z/100:=by simpa only [t,Real.log_exp] using Real.log_le_log (zero_lt_one.trans_le c1) c_le
  obtain ⟨r,hlo,hhi,acc⟩:=CentralBand.logarithms base c1 ep (eq ▸ (show 100000≤z by linarith)) (eq ▸ floor) (eq ▸ cl) (eq ▸ left) (eq ▸ right)
  have hh:0<H:=np.trans_le (Balance.crossing base c1 ep).1
  rw [←eq] at hlo hhi acc
  change 6/5*z≤Real.log H at hlo
  change Real.log H≤47/25*z at hhi
  change Real.log (H*ε*n)≤ -(3*z/20) at acc
  have zp:=zero_lt_one.trans_le z1
  have pp:=pow_pos zp 11
  have p1:1≤z^11:=one_le_pow₀ z1
  have lc:=Real.log_le_log pp (le_monomial z1 powbound (show 11≤2000000 by decide))
  rw [Real.log_exp] at lc
  have warm:0<H*z^11:=mul_pos hh pp
  refine ⟨r,scale eq np hh ep hlo (by linarith only [hhi,z1]) (by linarith only [acc,z1]) zp.le,?_⟩
  apply scale eq np warm ep
  · rw [Real.log_mul hh.ne' pp.ne'];linarith only [hlo,Real.log_nonneg p1]
  · rw [Real.log_mul hh.ne' pp.ne'];linarith only [hhi,lc,z1]
  · rw [show H*z^11*ε*n=(H*ε*n)*z^11 by ring,Real.log_mul (mul_pos (mul_pos hh ep) np).ne' pp.ne']
    linarith only [acc,lc,z1]
  · exact zp.le

end LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits
