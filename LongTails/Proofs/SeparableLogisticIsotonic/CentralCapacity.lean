import LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralCapacity

open CentralDesign CentralUnits

def shrink (z:ℝ) := (2:ℝ)^112*z^16

def donorScale (z:ℝ) := (2:ℝ)^112*z^5

lemma shrink_range {z:ℝ} (large:128≤z) : 1≤shrink z ∧ shrink z≤z^32 := by
  have z1:1≤z:=by linarith
  refine ⟨one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ z1),?_⟩
  unfold shrink
  have b:(2:ℝ)^112≤z^16:=by
    calc
      _ = (128:ℝ)^16:=by norm_num
      _ ≤ _:=pow_le_pow_left₀ (by norm_num) large 16
  simpa only [←pow_add] using mul_le_mul_of_nonneg_right b (pow_nonneg (zero_le_one.trans z1) 16)

lemma amplitude {z t h q:ℝ} (large:100000000≤z) (big:z^2000000≤t)
    (lo:t^120≤h) (hi:h≤t^190) (qn:0≤q) (eq:shrink z*q^4=h) :
    1≤t ∧ t≤q ∧ q^4≤h ∧ q^2≤t^95 := by
  have z1:1≤z:=by linarith only [large]
  have jt:z≤t:=by simpa only [pow_one] using le_monomial z1 big (show 1≤2000000 by decide)
  have t1:=z1.trans jt
  have tp:=zero_lt_one.trans_le t1
  obtain ⟨F1,Fcap⟩:=shrink_range (by linarith only [large] : 128≤z)
  have raw:q^4≤h:=by rw [←eq];simpa only [one_mul] using mul_le_mul_of_nonneg_right F1 (pow_nonneg qn 4)
  refine ⟨t1,?_,raw,?_⟩
  · by_contra! short
    have lt:q^4<t^4:=pow_lt_pow_left₀ short qn (by decide)
    have hh:=mul_lt_mul_of_pos_left lt (zero_lt_one.trans_le F1)
    have upper:=mul_le_mul_of_nonneg_right (Fcap.trans (le_monomial z1 big (show 32≤2000000 by decide))) (pow_nonneg tp.le 4)
    rw [eq] at hh
    have small:t^5≤t^120:=pow_le_pow_right₀ t1 (by decide)
    rw [show t^5=t*t^4 by ring] at small
    exact (hh.trans_le (upper.trans (small.trans lo))).false
  · apply (sq_le_sq₀ (sq_nonneg q) (pow_nonneg tp.le _)).mp
    convert raw.trans hi using 1 <;> ring

lemma thermometer {z t h n A C:ℝ} (large:100000000≤z) (big:z^2000000≤t)
    (id:t=Real.exp (z/100)) (np:0<n) (hp:0<h) (ap:0≤A) (cp:0<C) (price:C≤2*z^2)
    (nh:n≤h) (ah:A≤h) (top:h≤t^190) :
    let P:=(2+h+n+A+C)^4
    let κ:=20*Real.log P+2
    let L:=16384*(1+C+max 16 C+(levels z:ℝ)+κ)^2
    2≤P ∧ 0≤κ ∧ κ≤162*z ∧ 0≤L ∧ L≤z^5 ∧ L≤589824*z^4 := by
  intro P κ L
  have z1:1≤z:=by linarith only [large]
  have jt:z≤t:=by simpa only [pow_one] using le_monomial z1 big (show 1≤2000000 by decide)
  have t1:=z1.trans jt
  have tp:=zero_lt_one.trans_le t1
  have c3:C≤z^3:=price.trans (by nlinarith only [mul_nonneg (show 0≤z-2 by linarith) (sq_nonneg z)])
  have ct:=c3.trans (le_monomial z1 big (by decide))
  have t190: t≤t^190:=by simpa only [pow_one] using pow_le_pow_right₀ t1 (show 1≤190 by decide)
  have base:2≤2+h+n+A+C:=by linarith
  have P2:2≤P:=by
    have x:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) base 4
    change 2≤(2+h+n+A+C)^4;linarith only [x]
  have mt:2+h+n+A+C≤t^191:=by
    rw [pow_succ t 190];nlinarith only [nh,ah,top,ct,t190,jt,large,
      mul_le_mul_of_nonneg_left (show 5≤t by linarith only [jt,large]) (pow_nonneg tp.le 190)]
  have pst:P≤Real.exp (764*z/100):=by
    calc
      _ ≤ (t^191)^4:=pow_le_pow_left₀ (by positivity) mt 4
      _ = t^764:=(pow_mul ..).symm
      _ = _:=by rw [id,exp_pow];norm_num
  have lp:=Real.log_le_log (zero_lt_two.trans_le P2) pst
  rw [Real.log_exp] at lp
  have pos:0≤κ:=by dsimp only [κ];linarith only [Real.log_nonneg (show 1≤P by linarith)]
  have ub:κ≤162*z:=by dsimp only [κ];linarith only [lp,large]
  refine ⟨P2,pos,ub,by dsimp [L];positivity,?_⟩
  have mx:max 16 C≤2*z^2:=max_le (by nlinarith only [large,sq_nonneg (z-1)]) price
  have bound:1+C+max 16 C+(levels z:ℝ)+κ≤6*z^2:=by
    nlinarith only [mx,price,(levels_bounds z1).2,ub,large,
      mul_nonneg (show 0≤z-200 by linarith only [large]) (zero_le_one.trans z1)]
  have sq:=pow_le_pow_left₀ (by positivity : 0≤1+C+max 16 C+(levels z:ℝ)+κ) bound 2
  constructor
  · dsimp only [L];nlinarith only [sq,mul_nonneg (show 0≤z-589824 by linarith only [large]) (show 0≤z^4 by positivity)]
  · dsimp only [L];nlinarith only [sq]

end LongTails.Proofs.SeparableLogisticIsotonic.CentralCapacity
