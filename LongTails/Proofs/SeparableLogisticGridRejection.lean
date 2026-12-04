import LongTails.Proofs.SeparableLogisticCornerGrid

namespace LongTails.Proofs.SeparableLogisticGridRejection

open SeparableLogisticCornerGrid

lemma keep (X Y t s K v Z d : ℤ) (hd : 0<d) (hK : 0<K) (z : ℚ) (hz : z≤(Z:ℚ)/d)
    (hD : 0<z-(v:ℚ)/(M:ℚ)^3+32*(E:ℚ)/M)
    (hval : ((X+Y+2*t:ℤ):ℚ)/M*(z-(v:ℚ)/(M:ℚ)^3+32*(E:ℚ)/M)+
      (((M+s:ℤ):ℚ)/M)^2*((K:ℚ)/(M:ℚ)^2) ≤ (33/4)*((K:ℚ)/(M:ℚ)^2)*(z-(v:ℚ)/(M:ℚ)^3+32*(E:ℚ)/M)) :
    reject X Y t s K v Z d=false := by
  let m := (M:ℚ)
  let A := ((X+Y+2*t:ℤ):ℚ)/m
  let k := (K:ℚ)/m^2
  let b := ((M+s:ℤ):ℚ)/m
  let D := z-(v:ℚ)/m^3+32*(E:ℚ)/m
  let H := (Z:ℚ)/d-(v:ℚ)/m^3+32*(E:ℚ)/m
  have hm : 0<m := by norm_num [m,M]
  have hd' : (0:ℚ)<d := by exact_mod_cast hd
  have hk : 0<k := div_pos (by exact_mod_cast hK) (sq_pos_of_pos hm)
  change A*D+b^2*k≤33/4*k*D at hval
  change 0<D at hD
  have hco : 0≤33/4*k-A := by
    apply (mul_nonneg_iff_of_pos_right hD).mp
    nlinarith only [hval,mul_nonneg (sq_nonneg b) hk.le]
  have hle : D≤H := by dsimp [D,H]; linarith only [hz]
  have hp : 0<H := hD.trans_le hle
  have he : A*H+b^2*k≤33/4*k*H := by nlinarith only [hval,mul_le_mul_of_nonneg_left hle hco]
  let P := M^3*Z-v*d+32*E*M^2*d
  let S := M^3*d
  have hS : (0:ℚ)<S := by dsimp only [S]; exact_mod_cast (show (0:ℤ)<M^3*d by positivity [show (0:ℤ)<M by decide])
  have eqP : H*S=(P:ℚ) := by
    dsimp only [H,S,P,m]; push_cast; field_simp [show (M:ℚ)≠0 from hm.ne']
  have hP : 0<P := by exact_mod_cast (mul_pos hp hS).trans_eq eqP
  have hh := mul_le_mul_of_nonneg_right he (show 0≤4*m^4*(S:ℚ) by positivity)
  have hh' : 4*(X+Y+2*t)*M^3*P+4*(M+s)^2*K*S≤33*K*M^2*P := by
    apply (Int.cast_le (R:=ℚ)).mp
    push_cast
    dsimp only [A,k,b,m] at hh
    push_cast at hh
    have h₁ : (↑X+(↑Y:ℚ)+2*↑t)/M*(4*(M:ℚ)^4) = 4*(↑X+↑Y+2*↑t)*M^3 := by field_simp [show (M:ℚ)≠0 from hm.ne']
    have h₂ : (((M:ℚ)+s)/M)^2*(K/(M:ℚ)^2)*(4*(M:ℚ)^4)=4*(M+s:ℚ)^2*K := by field_simp [show (M:ℚ)≠0 from hm.ne']
    have h₃ : (33/4:ℚ)*(K/(M:ℚ)^2)*(4*(M:ℚ)^4)=33*K*(M:ℚ)^2 := by field_simp [show (M:ℚ)≠0 from hm.ne']
    rw [← eqP]
    linear_combination hh - (H*(S:ℚ))*h₁ - (S:ℚ)*h₂ + (H*(S:ℚ))*h₃
  apply decide_eq_false_iff_not.mpr
  change ¬(P≤0 ∨ 33*K*M^2*P<4*(X+Y+2*t)*M^3*P+4*(M+s)^2*K*S)
  exact not_or_intro hP.not_ge hh'.not_gt

end LongTails.Proofs.SeparableLogisticGridRejection
