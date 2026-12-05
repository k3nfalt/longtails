import LongTails.Proofs.SeparableLogisticThermalLabels
import LongTails.Proofs.SeparableLogisticThermalAngle

namespace LongTails.Proofs.SeparableLogisticThermalParameters

noncomputable def threshold (B y : ℝ) := 1/(2^24*B*y^128)
noncomputable def level (B y : ℝ) := 512*y^33/B
noncomputable def origin (B y : ℝ) := y^128/B

lemma bounds {B y : ℝ} (yp : 32≤y) (low : y^64≤B) (high : B≤(y^64)^3) :
    0<threshold B y ∧ 0≤level B y ∧
    Real.log (1/threshold B y)≤B*(1/y^32)*level B y ∧
    64*(y^64)*level B y≤origin B y/y^4 := by
  have gy : 0<y := by linarith only [yp]
  have one : 1≤y := by linarith only [yp]
  have bp := (pow_pos gy 64).trans_le low
  have lg := Real.log_le_log bp high
  rw [Real.log_pow,Real.log_pow] at lg
  norm_num only [Nat.cast_ofNat] at lg
  have pow : (32768:ℝ)≤y^27 := by
    have cmp := pow_le_pow_left₀ (by norm_num : 0≤(32:ℝ)) yp 27
    exact le_trans (by norm_num) cmp
  refine ⟨by dsimp [threshold];positivity,by dsimp [level];positivity,?_,?_⟩
  · have id : 1/threshold B y=2^24*B*y^128 := by dsimp [threshold];simp
    rw [id,Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) bp.ne',
      Real.log_pow,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    have eq : B*(1/y^32)*level B y=512*y := by dsimp [level];field_simp
    rw [eq]
    linarith only [lg,Real.log_le_sub_one_of_pos gy,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),yp]
  · dsimp only [level,origin]
    field_simp
    nlinarith only [pow]

lemma noise {B y : ℝ} (yp : 32≤y) (low : y^64≤B) :
    let m := 1/(16*B)
    let g := 1/y^32
    let α := 1/y^4
    256*threshold B y≤2*g^2*(g*m) ∧ threshold B y≤g*m/16 ∧
      2*threshold B y≤α*(g*m) ∧ 0<m ∧ m≤1 ∧ 0<α ∧ α≤1/64 := by
  intro m g α
  have gy : 0<y := by linarith only [yp]
  have one : 1≤y := by linarith only [yp]
  have bp := (pow_pos gy 64).trans_le low
  have b1 := (one_le_pow₀ (n:=64) one).trans low
  have y4 : (64:ℝ)≤y^4 := (by norm_num : (64:ℝ)≤32^4).trans (pow_le_pow_left₀ (by norm_num) yp 4)
  dsimp only [threshold,g,m,α]
  refine ⟨?_,?_,?_,by positivity,?_,by positivity,?_⟩
  · field_simp
    nlinarith only [one_le_pow₀ (n:=32) one]
  · field_simp
    nlinarith only [one_le_pow₀ (n:=96) one]
  · field_simp
    nlinarith only [one_le_pow₀ (n:=92) one]
  · rw [div_le_one (by positivity)];linarith only [b1]
  · exact one_div_le_one_div_of_le (by norm_num) y4

end LongTails.Proofs.SeparableLogisticThermalParameters
