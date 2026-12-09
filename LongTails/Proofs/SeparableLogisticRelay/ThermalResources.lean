import LongTails.Proofs.SeparableLogisticRelay.RelayCycleScale
import LongTails.Proofs.SeparableLogisticRelayThermostat

namespace LogisticUniformRelay

open Real LongTails.Proofs.SeparableLogisticRelayThermostat

lemma index_square (j : ℕ) (big : 80≤j) : (j:ℝ)^2≤(2:ℝ)^j/10^10 := by
  induction j with
  | zero => omega
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le big with e|lt
    · rw [←e];norm_num
    have n : 80≤ i := by omega
    have q := ih n
    have ir : (80:ℝ)≤ i := by exact_mod_cast n
    rw [Nat.cast_succ,pow_succ (2:ℝ) i]
    nlinarith only [q,ir,sq_nonneg ((i:ℝ)-2)]

lemma thermal_resources {B D : ℝ} (j : ℕ) (big : 80≤j) (d1 : 1≤D)
    (band : 8*D≤Real.log ((2:ℝ)^j)) (scaled : 10^6*D*(2:ℝ)^j≤B) :
    let T:ℝ:=2^j
    10^6*T≤B ∧ D*(j/(T/300)+3*T/B)≤1/100 ∧ 4*D*(j/B)≤1/100 ∧
    2*(1+Real.log (100*D*T))≤T ∧ 100*D*T≤B ∧ 1≤T ∧ 100≤Real.sqrt T := by
  intro T
  have tp : 0<T := by dsimp only [T];positivity
  have dp : 0<D := zero_lt_one.trans_le d1
  have bp : 0<B := lt_of_lt_of_le (mul_pos (mul_pos (by norm_num) dp) tp) scaled
  obtain ⟨hu,jl,_⟩ := powers j big
  change 10^22≤T at hu
  change (j:ℝ)≤T/10^8 at jl
  have dt := mul_le_mul_of_nonneg_right d1 tp.le
  have s0 : 10^6*T≤B := by nlinarith only [dt,scaled]
  have jpos := Nat.cast_nonneg j (α:=ℝ)
  have dJ : D≤j := by
    rw [Real.log_pow] at band
    nlinarith only [band,d1,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le jpos]
  have dq : D*(j:ℝ)≤T/10^10 := (mul_le_mul_of_nonneg_right dJ jpos).trans (by simpa only [pow_two] using index_square j big)
  have one : D*(j/(T/300))≤1/1000 := by
    rw [div_div_eq_mul_div,←mul_div_assoc,div_le_iff₀ tp]
    nlinarith only [dq,hu]
  have two : D*(3*T/B)≤1/1000 := by
    rw [←mul_div_assoc,div_le_iff₀ bp];nlinarith only [scaled,mul_pos dp tp]
  have jT : (j:ℝ)≤T := by linarith only [jl,hu]
  have three : 4*D*(j/B)≤1/100 := by
    rw [←mul_div_assoc,div_le_iff₀ bp]
    nlinarith only [mul_le_mul_of_nonneg_left jT dp.le,scaled,mul_pos dp tp]
  have lln : Real.log T≤T/1000 := by
    have q := Real.log_le_sub_one_of_pos (div_pos tp (by norm_num : (0:ℝ)<10000))
    rw [Real.log_div tp.ne' (by norm_num)] at q
    linarith only [q,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10000),hu]
  have logd := Real.log_le_log dp (dJ.trans jT)
  have L : 2*(1+Real.log (100*D*T))≤T := by
    rw [Real.log_mul (by positivity) tp.ne',Real.log_mul (by norm_num) dp.ne']
    linarith only [lln,logd,hu,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  have rt : 100≤Real.sqrt T := (Real.le_sqrt (by norm_num) tp.le).mpr (by linarith only [hu])
  refine ⟨s0,?_,three,L,?_,by linarith only [hu],rt⟩
  · nlinarith only [one,two]
  · nlinarith only [scaled,mul_pos dp tp]

end LogisticUniformRelay
