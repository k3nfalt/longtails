import LongTails.Proofs.SeparableLogisticIsotonic.Ruler

namespace LongTails.Proofs.SeparableLogisticIsotonic.CrossoverSize

open LongTails.Algorithms.SeparableLogisticContactStep


open LogisticRenewal.Thermal Balance Ruler

lemma ruler_power {A C:ℝ} (size:1≤A) (price:4096*Real.log A+4≤C) :
    A^10≤(2048:ℝ)^10*(envelope A C:ℝ)^11 := by
  obtain ⟨d,lo,hi⟩:=exists_nat_pow_near size (by norm_num : (1:ℝ)<2048)
  have ll:=Real.log_le_log (by positivity) lo
  rw [Real.log_pow] at ll
  have logb:1≤Real.log (2048:ℝ):=(Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith only [Real.exp_one_lt_three])
  have dt:(d:ℝ)≤(d:ℝ)*Real.log 2048:=by simpa only [mul_one] using mul_le_mul_of_nonneg_left logb (Nat.cast_nonneg d)
  have dl:=dt.trans ll
  have count:=length (C:=C) d lo (by linarith only [price,dl])
  have c:(1024:ℝ)^d≤envelope A C:=by exact_mod_cast count
  have id:((2048:ℝ)^d)^10=((1024:ℝ)^d)^11:=by
    rw [←pow_mul,←pow_mul,Nat.mul_comm d 10,Nat.mul_comm d 11,pow_mul,pow_mul]
    norm_num
  calc
    A^10≤((2048:ℝ)^(d+1))^10:=pow_le_pow_left₀ (by positivity) hi.le _
    _ = (2048:ℝ)^10*((1024:ℝ)^d)^11:=by rw [pow_succ (2048:ℝ) d,mul_pow,id,mul_comm]
    _ ≤ _:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) c 11) (by positivity)

lemma low {n C ε:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε) :
    let H:=scale n C ε
    1≤131072*H^2*ε := by
  intro H
  obtain ⟨ge,atH,_⟩:=crossing np cp ep
  have hp:0<H:=lt_of_lt_of_le (by linarith : 0<n) ge
  have cp':0<C:=by linarith
  have maxcap:=cap (A:=131072*H) (C:=C) (by positivity)
  have paid:=atH.trans (mul_le_mul_of_nonneg_left maxcap (show 0≤H*ε by positivity))
  apply le_of_mul_le_mul_right (a:=C) _ cp'
  change C≤H*ε*(131072*H*C) at paid
  linarith only [paid,show H*ε*(131072*H*C)=(131072*H^2*ε)*C by ring]

lemma high {n C ε:ℝ} (np:1≤n) (cp:1≤C) (ep:0<ε)
    (price:4096*Real.log (131072*scale n C ε)+4≤C) :
    let H:=scale n C ε
    H=n ∨ H^21*ε^11≤2^21*C^11 := by
  intro H
  obtain ⟨ge,_,same|⟨above,prior⟩⟩:=crossing np cp ep
  · exact Or.inl same
  right
  let h:=H/2
  have hp:0<h:=lt_of_lt_of_le (by linarith : 0<n) above
  have size:1≤131072*h:=by linarith only [np,show n≤h from above]
  have lp:=Real.log_le_log (show 0<131072*h by positivity) (show 131072*h≤131072*H by dsimp only [h];linarith only [show 0≤H/2 from hp.le])
  let W:=(envelope (131072*h) C:ℝ)
  have small: (131072*h)^10≤(2048:ℝ)^10*W^11:=ruler_power size (by linarith only [price,lp])
  have cap': h^10≤W^11:=by
    rw [mul_pow] at small
    nlinarith only [small,show 0≤h^10 by positivity,show 0≤W^11 by positivity]
  have cap'':(h*ε*W)^11≤C^11:=pow_le_pow_left₀ (by positivity) (show h*ε*W<C from prior).le _
  have paid:=mul_le_mul_of_nonneg_left cap' (show 0≤(h*ε)^11 by positivity)
  rw [mul_pow (h*ε) W] at cap''
  have hit:h^21*ε^11≤C^11:=by convert paid.trans cap'' using 1;ring
  have eq:H=2*h:=by dsimp [h];ring
  rw [eq,mul_pow,mul_assoc];gcongr

end LongTails.Proofs.SeparableLogisticIsotonic.CrossoverSize
