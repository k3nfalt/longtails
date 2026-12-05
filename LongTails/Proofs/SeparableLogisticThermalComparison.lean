import LongTails.Proofs.SeparableLogisticThreeSampleScale

namespace LongTails.Proofs.SeparableLogisticThermalComparison

lemma wide {H c : ℝ} (cp : 0<c) :
    let G := 1+Real.log (max 1 (H/c))
    1≤G ∧ (2144*H>2^62*c*G → 2^40*c<H) := by
  intro G
  have ln := Real.log_nonneg (le_max_left 1 (H/c))
  have gone : 1≤G := by dsimp only [G];linarith only [ln]
  refine ⟨gone,?_⟩
  intro active
  nlinarith only [active,cp,mul_le_mul_of_nonneg_left gone cp.le]

lemma middle {H c ε : ℝ} (cp : 0<c) (low : 4*c<H) (hi : H≤(4*c)^2)
    (norm : H^2*ε=1) :
    let B := H^2/(4*c)
    4*c≤B ∧ B≤(4*c)^3 ∧ B*(4*c*ε)=1 ∧
      2^56*(4*c)^2*(1+Real.log (1+B/(4*c)))≤c*(2^62*c*(1+Real.log (max 1 (H/c)))) := by
  intro B
  have cpos : 0<4*c := by positivity
  have hp := cpos.trans low
  have hg := mul_self_le_mul_self cpos.le low.le
  have hh := mul_self_le_mul_self hp.le hi
  have u : 1≤H/c := (le_div_iff₀ cp).mpr (by linarith only [low,cp])
  have den : B*(4*c)=H^2 := div_mul_cancel₀ _ cpos.ne'
  refine ⟨(le_div_iff₀ cpos).mpr (by nlinarith only [hg]),
    (div_le_iff₀ cpos).mpr (by nlinarith only [hh]),?_,?_⟩
  · rw [←mul_assoc,den,norm]
  have root : 1+B/(4*c)≤(H/c)^2 := by
    rw [div_pow,le_div_iff₀ (sq_pos_of_pos cp)]
    have id : (1+B/(4*c))*c^2=c^2+H^2/16 := by dsimp only [B];field_simp;ring
    rw [id];nlinarith only [hg,sq_nonneg c]
  have l := Real.log_le_log (by dsimp only [B];positivity) root
  rw [Real.log_pow] at l
  rw [max_eq_right u]
  norm_num only [Nat.cast_ofNat] at l
  nlinarith only [mul_le_mul_of_nonneg_left l (sq_nonneg c),
    mul_nonneg (sq_nonneg c) (Real.log_nonneg u),sq_nonneg c]

lemma far {H c ε : ℝ} (big : 32^64≤4*c) (hp : 0<H) (ep : 0<ε)
    (far : (4*c)^2<H) (norm : H^2*ε=1) :
    let L := Real.log (1/ε)
    1≤L ∧ 2*Real.log c+16≤L ∧
      2^20*c^2*L≤c*(2^62*c*(1+Real.log (max 1 (H/c)))) := by
  intro L
  have csize : (2:ℝ)^32≤c := by linarith only [big]
  have cp : 0<c := lt_of_lt_of_le (by norm_num) csize
  have lc := Real.log_le_log (by norm_num : (0:ℝ)<2^32) csize
  rw [Real.log_pow] at lc
  have lg : 16≤Real.log c := by norm_num only [Nat.cast_ofNat] at lc;linarith only [lc,Real.log_two_gt_d9]
  have f : c^2≤H := by nlinarith only [far,sq_nonneg c]
  have l := Real.log_le_log (sq_pos_of_pos cp) f
  rw [Real.log_pow] at l
  have id : L=2*Real.log H := by
    have a : 1/ε=H^2 := (eq_div_iff ep.ne').mpr norm |>.symm
    dsimp only [L];rw [a,Real.log_pow];norm_num
  have u : 1≤H/c := (le_div_iff₀ cp).mpr (by nlinarith only [f,sq_nonneg (c-1),csize])
  rw [max_eq_right u,Real.log_div hp.ne' cp.ne']
  norm_num only [Nat.cast_ofNat] at l
  refine ⟨by linarith only [lg,l,id],by linarith only [lg,l,id],?_⟩
  have v : L≤4*(Real.log H-Real.log c) := by linarith only [l,id]
  nlinarith only [mul_le_mul_of_nonneg_left v (sq_nonneg c),
    mul_nonneg (sq_nonneg c) (by linarith only [lg,l] : 0≤Real.log H-Real.log c),sq_nonneg c]

lemma compact {H c ε : ℝ} (c1 : 1≤c) (small : 4*c≤32^64) (above : 2^40*c<H)
    (ep : 0<ε) (norm : H^2*ε=1) :
    let L := Real.log (1/ε)
    1≤L ∧ 2*Real.log c+16≤L ∧
      2^20*c^2*L≤c*(2^62*c*(1+Real.log (max 1 (H/c)))) := by
  intro L
  have cp := zero_lt_one.trans_le c1
  have hp := (mul_pos (by norm_num : (0:ℝ)<2^40) cp).trans above
  have pos := Real.log_nonneg c1
  have big := Real.log_le_log (mul_pos (by norm_num : (0:ℝ)<2^40) cp) above.le
  rw [Real.log_mul (by norm_num) cp.ne',Real.log_pow] at big
  have pow_eq : (32:ℝ)^64=2^320 := by rw [show (32:ℝ)=2^5 by norm_num,←pow_mul]
  have cb : c≤32^64 := by linarith only [small,c1]
  have sup := Real.log_le_log cp (cb.trans_eq pow_eq)
  rw [Real.log_pow] at sup
  norm_num only [Nat.cast_ofNat] at sup big
  have id : L=2*Real.log H := by
    have a : 1/ε=H^2 := (eq_div_iff ep.ne').mpr norm |>.symm
    dsimp only [L];rw [a,Real.log_pow];norm_num
  have dom : 16≤Real.log H-Real.log c := by linarith only [big,Real.log_two_gt_d9]
  have cap : Real.log c≤320 := by linarith only [sup,Real.log_two_lt_d9]
  have u : 1≤H/c := (le_div_iff₀ cp).mpr (by linarith only [above,c1])
  rw [max_eq_right u,Real.log_div hp.ne' cp.ne']
  refine ⟨by linarith only [pos,dom,id],by linarith only [dom,id],?_⟩
  have v : L≤1024*(1+Real.log H-Real.log c) := by linarith only [id,cap,dom]
  nlinarith only [mul_le_mul_of_nonneg_left v (sq_nonneg c),
    mul_nonneg (sq_nonneg c) (by linarith only [dom] : 0≤Real.log H-Real.log c),sq_nonneg c]

end LongTails.Proofs.SeparableLogisticThermalComparison
