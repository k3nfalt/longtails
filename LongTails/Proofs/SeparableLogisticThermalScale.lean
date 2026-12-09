import LongTails.Proofs.SeparableLogisticCoreDepth

namespace LongTails.Proofs.SeparableLogisticThermalScale

open Real

lemma paid {c H:ℝ} (hp:0<H) (cp:0<c) (cap:c≤H^3) {T:ℕ} (tp:0<T)
    (price:(T:ℝ)≤c*H/exp (10^34)) :
    10^122≤H ∧ 2^514≤H ∧
    (T:ℝ)≤c*H/10^45 ∧ (T:ℝ)≤(sqrt (c*H)/10^36)^2/exp 38000:=by
  have one:(1:ℝ)≤T:=by exact_mod_cast tp
  have K:exp (10^34)≤c*H:=by simpa only [one_mul] using (le_div_iff₀ (exp_pos _)).mp (one.trans price)
  have h4:c*H≤H^4:=by nlinarith only [mul_le_mul_of_nonneg_right cap hp.le]
  have u:=log_le_log (exp_pos _) (K.trans h4)
  rw [log_exp,log_pow,Nat.cast_ofNat] at u
  have big:2000≤log H:=by linarith only [u]
  have h122:10^122≤H:=by
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow,Nat.cast_ofNat];linarith only [big,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
  have h514:2^514≤H:=by
    apply (log_le_log_iff (by positivity) hp).mp
    rw [log_pow,Nat.cast_ofNat];linarith only [big,log_two_lt_d9]
  have ch:0≤c*H:=mul_nonneg cp.le hp.le
  have fine:10^45≤exp (10^34):=by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_pow,Nat.cast_ofNat,log_exp]
    linarith only [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
  have cover:(10^36)^2*exp 38000≤exp (10^34):=by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [log_mul (by positivity) (exp_pos _).ne',log_exp,log_exp,log_pow,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_le_sub_one_of_pos (by norm_num:(0:ℝ)<10)]
  refine ⟨h122,h514,price.trans (div_le_div_of_nonneg_left ch (by norm_num) fine),?_⟩
  rw [div_pow,sq_sqrt ch,div_div]
  exact price.trans (div_le_div_of_nonneg_left ch (by positivity) cover)

end LongTails.Proofs.SeparableLogisticThermalScale
