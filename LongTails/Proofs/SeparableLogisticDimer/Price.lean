import LongTails.Proofs.SeparableLogisticPairedClock.PowerCount
open Real
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

lemma paid {k j:ℕ}{c S:ℝ}(kp:1≤(k:ℝ))(space:16*(k:ℝ)≤c)
    (cash:(k:ℝ)*log (c/k)≤ S/4)(init:log (256*c)≤S/4)
    (burn:256*(j:ℝ)*k≤c*S):
    4*(1/(exp S)^2)≤((1-8*(k:ℝ)/c)^2)^j*((k:ℝ)/c)^(k-1)*(1/(64*c)):=by
  have cp:0<c:=by linarith only [kp,space]
  have kr:0<(k:ℝ):=by linarith only [kp]
  let x:=8*(k:ℝ)/c
  let P:=1-x
  have xp:0≤x:=by dsimp [x];positivity
  have xl:x≤1/2:=(div_le_iff₀ cp).mpr (by linarith only [space])
  have pp:0<P:=by dsimp only [P];linarith only [xl]
  have ld:=one_sub_inv_le_log_of_pos pp
  have inv:1/P≤1+2*x:=by rw [div_le_iff₀ pp];dsimp only [P];nlinarith only [mul_nonneg xp (sub_nonneg.mpr xl)]
  have cost:-2*x≤log P:=by rw [←one_div] at ld;linarith only [inv,ld]
  have burn':32*(j:ℝ)*k/c≤S/8:=(div_le_iff₀ cp).mpr (by nlinarith only [burn])
  have per:-(S/8)≤2*(j:ℝ)*log P:=by
    have z:=mul_le_mul_of_nonneg_left cost (show 0≤2*(j:ℝ) by positivity)
    dsimp only [x] at z;ring_nf at z burn' ⊢;linarith only [z,burn']
  have kl:0≤log (c/k):=log_nonneg ((one_le_div kr).mpr (by linarith only [space,kp]))
  have d:((k-1:ℕ):ℝ)≤k:=Nat.cast_le.mpr (Nat.sub_le ..)
  have cm:((k-1:ℕ):ℝ)*log (c/k)≤S/4:=(mul_le_mul_of_nonneg_right d kl).trans cash
  have ln:log ((k:ℝ)/c)= -log (c/k):=by rw [log_div kr.ne' cp.ne',log_div cp.ne' kr.ne'];ring
  have cons:log (256*c)=log 4+log (64*c):=by
    rw [←log_mul (by norm_num) (by positivity)];congr 1;ring
  have posK:0<(k:ℝ)/c:=div_pos kr cp
  change _≤(P^2)^j*((k:ℝ)/c)^(k-1)*(1/(64*c))
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_mul (by norm_num) (by positivity),one_div,log_inv,log_pow,log_exp,
      log_mul (mul_pos (pow_pos (sq_pos_of_pos pp) _) (pow_pos posK _)).ne' (by positivity),
      log_mul (pow_pos (sq_pos_of_pos pp) _).ne' (pow_pos posK _).ne',log_pow,log_pow,log_pow,ln,
      one_div,log_inv]
  norm_num only [Nat.cast_ofNat];rw [cons] at init
  linarith only [per,cm,init,mul_nonneg kr.le kl,cash]
end
end LongTails.Proofs.SeparableLogisticDimer
