import LongTails.Proofs.SeparableLogisticDimer.Exceptions
open Real
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

lemma logChoose (n k:ℕ)(n0:0<n):
    log (((n+k).choose n:ℕ):ℝ)≤(n:ℝ)*(1+log (1+(k:ℝ)/n)):=by
  have np:(0:ℝ)<n:=by exact_mod_cast n0
  let r:=1+(k:ℝ)/n
  have rp:0<r:=by dsimp only [r];positivity
  have eq:((n+k:ℕ):ℝ)=r*n:=by dsimp only [r];push_cast;field_simp
  have a:=Nat.choose_le_pow_div (α:=ℝ) n (n+k)
  have b:=Real.pow_div_factorial_le_exp (n:ℝ) np.le n
  rw [eq,mul_pow,mul_div_assoc] at a
  have inc:=a.trans (mul_le_mul_of_nonneg_left b (pow_nonneg rp.le _))
  have cp:0<(((n+k).choose n:ℕ):ℝ):=by exact_mod_cast Nat.choose_pos (Nat.le_add_right n k)
  have h:=log_le_log cp inc
  rw [log_mul (pow_ne_zero _ rp.ne') (exp_pos _).ne',log_pow,log_exp] at h
  linarith only [h]

lemma binomialPrice {n K J H:ℕ}{c S:ℝ}(nr:5≤(n:ℝ))(nc:(n:ℝ)≤c)(sp:0≤S)
    (kcost:(K:ℝ)≤100*S)(jcost:(J:ℝ)≤3000*c)
    (cap:(H:ℝ)≤64*(n:ℝ)*c+4+((n+K).choose n:ℕ)*((n+J).choose n:ℝ)):
    log (1+(H:ℝ))≤64*n*(1+log (c/n)+log (1+S/n)):=by
  have np:0<(n:ℝ):=by linarith only [nr]
  have nn:0<n:=by exact_mod_cast np
  have cp:0<c:=np.trans_le nc
  have cn:1≤c/n:=(one_le_div np).mpr nc
  have s1:1≤1+S/n:=le_add_of_nonneg_right (div_nonneg sp np.le)
  let a:ℝ:=(n+K).choose n
  let b:ℝ:=(n+J).choose n
  have a1:1≤a:=by dsimp only [a];exact_mod_cast (show 1≤(n+K).choose n from Nat.choose_pos (by omega))
  have b1:1≤b:=by dsimp only [b];exact_mod_cast (show 1≤(n+J).choose n from Nat.choose_pos (by omega))
  have ab:1≤a*b:=one_le_mul_of_one_le_of_one_le a1 b1
  have nc1:1≤(n:ℝ)*c:=one_le_mul_of_one_le_of_one_le (by linarith only [nr]) (by linarith only [nr,nc])
  change (H:ℝ)≤64*(n:ℝ)*c+4+a*b at cap
  have scale:1+(H:ℝ)≤128*n*c*a*b:=by
    have w:=mul_le_mul_of_nonneg_left ab (show 0≤(n:ℝ)*c by positivity)
    have v:=mul_le_mul_of_nonneg_right nc1 (show 0≤a*b by linarith only [ab])
    nlinarith only [w,v,nc1,cap]
  have a0:=zero_lt_one.trans_le a1
  have b0:=zero_lt_one.trans_le b1
  have h:=log_le_log (show 0<1+(H:ℝ) by positivity) scale
  rw [log_mul (by positivity) b0.ne',log_mul (by positivity) a0.ne',log_mul (by positivity) cp.ne',log_mul (by norm_num) np.ne',
    show log 128=7*log 2 by rw [show (128:ℝ)=2^7 by norm_num,log_pow];norm_num] at h
  have lK:=logChoose n K nn
  have lJ:=logChoose n J nn
  change log a≤_ at lK
  change log b≤_ at lJ
  have kk:=div_le_div_of_nonneg_right kcost np.le
  have jj:=div_le_div_of_nonneg_right jcost np.le
  rw [mul_div_assoc] at kk jj
  have Z:=log_le_log (show 0<1+(K:ℝ)/n by positivity) (show 1+(K:ℝ)/n≤128*(1+S/n) by linarith only [kk,s1])
  have Y:=log_le_log (show 0<1+(J:ℝ)/n by positivity) (show 1+(J:ℝ)/n≤4096*(c/n) by linarith only [jj,cn])
  rw [log_mul (by norm_num) (by linarith only [s1]),show log 128=7*log 2 by rw [show (128:ℝ)=2^7 by norm_num,log_pow];norm_num] at Z
  rw [log_mul (by norm_num) (by linarith only [cn]),show log 4096=12*log 2 by rw [show (4096:ℝ)=2^12 by norm_num,log_pow];norm_num] at Y
  have w:=mul_le_mul_of_nonneg_left Z np.le
  have v:=mul_le_mul_of_nonneg_left Y np.le
  have lcn:=log_nonneg cn
  have ls:=log_nonneg s1
  have ncg:log c=log (c/n)+log n:=by rw [log_div cp.ne' np.ne'];ring
  nlinarith only [h,lK,lJ,w,v,ncg,log_le_sub_one_of_pos np,nr,mul_le_mul_of_nonneg_left log_two_lt_d9.le np.le,log_two_lt_d9,mul_nonneg (show 0≤(n:ℝ)-1 by linarith only [nr]) lcn,mul_nonneg np.le ls]

end
end LongTails.Proofs.SeparableLogisticDimer
