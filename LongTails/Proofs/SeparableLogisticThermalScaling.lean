import LongTails.Proofs.SeparableLogisticThermalParameters
import LongTails.Proofs.SeparableLogisticThermalPrices

namespace LongTails.Proofs.SeparableLogisticThermalScaling

lemma polynomial {B y Q b δ T : ℝ} (yp : 32≤y) (bp : 0≤B) (qn : 0≤Q) (bu : b^2≤1)
    (dp : 0≤δ) (du : δ≤2) (large : B≤(y^64)^3) (cap : Q≤512*y^64)
    (pure : δ*b^2*T≤65536*(1+Real.log (1+2*δ*b^2*B*Q))) : δ*b^2*T≤2^25*y := by
  have gy : 1≤y := by linarith only [yp]
  have y0 := zero_le_one.trans gy
  have c2 : 2≤y^64 := (by norm_num : (2:ℝ)≤32^64).trans (pow_le_pow_left₀ (by norm_num) yp 64)
  have upper := SeparableLogisticThermalPrices.capped c2 bp qn ((mul_le_of_le_one_right dp bu).trans du) large cap (mul_nonneg dp (sq_nonneg b))
  rw [Real.log_pow] at upper
  norm_num only [Nat.cast_ofNat] at upper
  rw [show 2*(δ*b^2)*B*Q=2*δ*b^2*B*Q by ring] at upper
  nlinarith only [pure,upper,Real.log_le_sub_one_of_pos (zero_lt_one.trans_le gy),yp]

lemma broad {y b δ Q P T : ℝ} (yp : 32≤y) (long : 1/y^8≤b) (dp : 0<δ)
    (_pp : 0<P) (qn : 0≤Q) (tn : 0≤T) (cost : δ*b^2*T≤2^25*y)
    (ret : P≤8*δ*y^64*Q) : P*T≤2^28*(y^64)^2*Q := by
  have y1 : 1≤y := by linarith only [yp]
  have gy := zero_lt_one.trans_le y1
  have y8 : 0<y^8 := by positivity
  have inv := (div_le_iff₀ y8).mp long
  have sq := pow_le_pow_left₀ zero_le_one inv 2
  rw [one_pow,mul_pow,←pow_mul] at sq
  norm_num only [Nat.reduceMul] at sq
  have mul := mul_le_mul_of_nonneg_right sq (mul_nonneg dp.le tn)
  have other := mul_le_mul_of_nonneg_right cost (pow_nonneg gy.le 16)
  have step : δ*T≤2^25*y^17 := by nlinarith only [mul,other]
  have comp := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ y1 (by decide : 17≤64)) (show 0≤2^25*y^64*Q by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right ret tn,mul_le_mul_of_nonneg_right step (by positivity : 0≤8*y^64*Q),comp]

lemma short {y b δ Q P T p : ℝ} (yp : 32≤y) (len : b≤1/y^8) (pitch : 1/y^4≤p)
    (g : 1≤2*y^64*(δ*b^2)) (pp : 0<P) (qn : 0≤Q) (tn : 0≤T)
    (cost : δ*b^2*T≤2^25*y) (ret : p*P≤8*y^64*b*Q) : P*T≤2^29*(y^64)^2*Q := by
  have y1 : 1≤y := by linarith only [yp]
  have gy := zero_lt_one.trans_le y1
  have p0 := (by positivity : 0<1/y^4).trans_le pitch
  have lb := (div_le_iff₀ (by positivity : 0<y^4)).mp pitch
  have bcap := (le_div_iff₀ (by positivity : 0<y^8)).mp len
  have yp8 : y≤y^8 := by simpa only [pow_one] using pow_le_pow_right₀ y1 (by decide : 1≤8)
  have y5 : y^5≤y^8 := pow_le_pow_right₀ y1 (by decide)
  have byp : b*y≤p := by
    by_cases bn : 0≤b
    · apply (mul_le_mul_iff_left₀ (by positivity : 0<y^4)).mp
      nlinarith only [lb,bcap,mul_le_mul_of_nonneg_left y5 bn]
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge bn) gy.le).trans p0.le
  have cost' : T≤2^26*y^64*y := by
    nlinarith only [mul_le_mul_of_nonneg_right g tn,mul_le_mul_of_nonneg_left cost (by positivity : 0≤y^64)]
  apply (mul_le_mul_iff_right₀ p0).mp
  nlinarith only [mul_le_mul_of_nonneg_left cost' (mul_nonneg p0.le pp.le),
    mul_le_mul_of_nonneg_right ret (by positivity : 0≤2^26*y^64*y),
    mul_le_mul_of_nonneg_right byp (by positivity : 0≤2^29*(y^64)^2*Q)]

end LongTails.Proofs.SeparableLogisticThermalScaling
