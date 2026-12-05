import LongTails.Proofs.SeparableLogisticIsotonic.SimultaneousRoom
import LongTails.Proofs.SeparableLogisticIsotonic.CoarseGreedy
import LongTails.Proofs.SeparableLogisticIsotonic.CrossoverSize

namespace LongTails.Proofs.SeparableLogisticIsotonic.Donor

open LogisticRenewal.Thermal LogisticRenewal.Motif

lemma prepare {h C F:ℝ} {d J:ℕ} (jp:0<J) (fp:1≤F) (hp:2*F≤h)
    (room:16777216*(J:ℝ)≤C) (fit:(2:ℝ)^d*(131072*h*C)<(2:ℝ)^J) (ds:(d:ℝ)≤128*(J:ℝ)) :
    let K:=(2:ℝ)^d*(262144*C*F)
    let loss:=(4:ℝ)^d*(2*K)
    ∃T:ℕ,(envelope (131072*h) C:ℝ)≤loss*((T:ℝ)+1) ∧
      admissible (h/F) (C-(d:ℝ)*(C/(256*J))) T := by
  intro K loss
  have j1:1≤(J:ℝ):=by exact_mod_cast jp
  have c1:1≤C:=by linarith
  have pos:0<h:=by linarith
  have f0:0<F:=by linarith
  let E:=(2:ℝ)^d*(131072*h*C)
  have a1:1≤E:=by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    apply one_le_mul_of_one_le_of_one_le _ c1;linarith
  have k1:1≤K:=by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
    apply one_le_mul_of_one_le_of_one_le _ fp;linarith
  have kp:0<K:=zero_lt_one.trans_le k1
  have nn:0≤(4:ℝ)^d:=by positivity
  obtain ⟨a,ga⟩:=(Balance.actual (show 0<131072*h by positivity)).mp (Balance.extremum (C:=C) (by linarith))
  obtain ⟨N,b,count,_,good⟩:=LogisticRenewal.Simultaneous.rounds jp (show 0<131072*h by positivity) room ga d fit ds
  obtain ⟨T,cap,word⟩:=shrink a1 kp ((Balance.actual (zero_lt_one.trans_le a1)).mpr ⟨b,good⟩)
  refine ⟨T,?_,?_⟩
  · have short:(N:ℝ)≤(⌈K⌉₊:ℝ)*((T:ℝ)+1):=by exact_mod_cast cap.le
    have k2: (⌈K⌉₊:ℝ)≤2*K:=by linarith only [Nat.ceil_lt_add_one kp.le,k1]
    have v:=short.trans (mul_le_mul_of_nonneg_right k2 (show 0≤(T:ℝ)+1 by positivity))
    exact count.trans ((mul_le_mul_of_nonneg_left v nn).trans_eq (mul_assoc ..).symm)
  · obtain ⟨a,size,price⟩:=word
    refine ⟨a,fun i hi=>⟨(size i hi).1,(size i hi).2.trans ?_⟩,price⟩
    have identity:E/K=h/(2*F):=by dsimp [E,K];field_simp;ring
    rw [identity]
    apply (le_div_iff₀ f0).mpr
    have cancel:h/(2*F)*F=h/2:=by field_simp
    nlinarith only [hp,cancel]

lemma duration {h q C V:ℝ} (q1:1≤q) (base:q^4≤h) (c1:1≤C) (v1:1≤V)
    (separated:(16*V*C)^2≤q) (price:4096*Real.log (131072*h)+4≤C)
    {T:ℕ} (count:(envelope (131072*h) C:ℝ)≤V*((T:ℝ)+1)) :
    8*C*q^3≤T ∧ (envelope (131072*h) C:ℝ)≤2*V*T := by
  let W:=(envelope (131072*h) C:ℝ)
  have qp:0<q:=zero_lt_one.trans_le q1
  have h1:1≤h:=(one_le_pow₀ q1).trans base
  have p:1≤16*V*C:=by nlinarith only [mul_le_mul v1 c1 zero_le_one (zero_le_one.trans v1)]
  have high: h^10≤W^11:=by
    have val:=CrossoverSize.ruler_power (show 1≤131072*h by linarith) price
    rw [mul_pow] at val
    nlinarith only [val,show 0≤h^10 by positivity,show 0≤W^11 from by dsimp [W];positivity]
  have spare:(16*V*C)^11≤q^7:=by
    calc
      _ ≤ (16*V*C)^14:=pow_le_pow_right₀ p (by decide)
      _ = ((16*V*C)^2)^7:=by rw [←pow_mul]
      _ ≤ _:=pow_le_pow_left₀ (by positivity) separated 7
  have lower:16*V*C*q^3≤W:=by
    apply le_of_pow_le_pow_left₀ (n:=11) (by decide) (show 0≤W from Nat.cast_nonneg _)
    calc
      _ = (16*V*C)^11*q^33:=by rw [mul_pow,←pow_mul]
      _ ≤ q^7*q^33:=mul_le_mul_of_nonneg_right spare (by positivity)
      _ = (q^4)^10:=by ring
      _ ≤ h^10:=pow_le_pow_left₀ (by positivity) base 10
      _ ≤ _:=high
  have num:16*C*q^3≤(T:ℝ)+1:=by
    apply le_of_mul_le_mul_left (a:=V) _ (zero_lt_one.trans_le v1)
    have l:=lower.trans count
    convert l using 1;ring
  have unit:1≤C*q^3:=one_le_mul_of_one_le_of_one_le c1 (one_le_pow₀ q1)
  constructor
  · linarith only [unit,num]
  · exact count.trans (by nlinarith only [mul_le_mul_of_nonneg_left (show 1≤(T:ℝ) by linarith only [unit,num]) (zero_le_one.trans v1)])

end LongTails.Proofs.SeparableLogisticIsotonic.Donor
