import LongTails.Proofs.SeparableLogisticRelay.VariableThermalHot
namespace LogisticUniformCollision.VariablePrice
open Real

lemma threshold {B c:ℝ} (bp:0<B) (cp:0<c) (deep:10^12≤log c) (below:B≤exp 1000*c*(log c)^2):
    (200*(B*((10:ℝ)^40/c)))^2000≤c:=by
  let V:=200*(B*((10:ℝ)^40/c))
  have vp:0<V:=by dsimp only [V];positivity
  have lp:0<log c:=by linarith only [deep]
  have z:B/c≤exp 1000*(log c)^2:=(div_le_iff₀ cp).mpr (by nlinarith only [below])
  have cap:V≤(200*(10:ℝ)^40*exp 1000)*(log c)^2:=by
    dsimp only [V];rw [show 200*(B*(10^40/c))=(200*10^40)*(B/c) by ring]
    nlinarith only [mul_le_mul_of_nonneg_left z (by positivity:0≤200*(10:ℝ)^40)]
  have L:=log_le_log vp cap
  rw [log_mul (by positivity) (pow_pos lp 2).ne',log_pow,log_mul (by positivity) (exp_pos _).ne',log_exp,
    log_mul (x:=(200:ℝ)) (y:=(10:ℝ)^40) (by norm_num) (by positivity),log_pow] at L
  have small:=log_le_sub_one_of_pos (div_pos lp (by norm_num:(0:ℝ)<10^5))
  rw [log_div lp.ne' (by norm_num),log_pow] at small
  apply (log_le_log_iff (pow_pos vp 2000) cp).mp
  rw [log_pow]
  norm_num only [Nat.cast_ofNat] at *
  linarith only [L,small,deep,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10),log_le_sub_one_of_pos (by norm_num : (0:ℝ)<200)]

end LogisticUniformCollision.VariablePrice
