import LongTails.Proofs.SeparableLogisticDimer.Binomial
open Real
namespace LongTails.Proofs.SeparableLogisticDimer
noncomputable section

def commonCap (n:ℕ)(c ε:ℝ):ℕ :=
  let K:=⌈log (16*c*max (n:ℝ) (1/ε))/log 2⌉₊
  let J:=⌈2700*c⌉₊
  ⌈16*(n:ℝ)*c⌉₊+1+(n+K).choose n*(n+J).choose n

lemma commonPriceControlled (n:ℕ){c ε S:ℝ}(n5:5≤(n:ℝ))(nc:(n:ℝ)≤c)(ep:0<ε)
    (precision:(n:ℝ)^2*ε<1)(sval:S=log (1/((n:ℝ)*ε))/12)
    (lcS:log c≤12*S):
    log (1+(commonCap n c ε:ℝ))≤64*n*(1+log (c/n)+log (1+S/n)):=by
  let K:=⌈log (16*c*max (n:ℝ) (1/ε))/log 2⌉₊
  let J:=⌈2700*c⌉₊
  have np:0<(n:ℝ):=by linarith only [n5]
  have cp:0<c:=np.trans_le nc
  have c1:1≤c:=by linarith only [nc,n5]
  have lc:=log_nonneg c1
  have ns: log (n:ℝ) ≤ 12*S := by
    have nf : (n:ℝ) ≤ 1/((n:ℝ)*ε) := by
      apply (le_div_iff₀ (mul_pos np ep)).mpr
      nlinarith only [precision]
    have h:=log_le_log np nf
    rw [sval]; linarith only [h]
  have l4:=log_le_log (by norm_num:0<(4:ℝ)) (by linarith only [n5]:4≤(n:ℝ))
  rw [show log 4=2*log 2 by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num] at l4
  have ss:0≤S:=by linarith only [ns,l4,log_two_gt_d9]
  have sm:(n:ℝ)≤1/ε:=by
    rw [le_div_iff₀ ep]
    nlinarith only [precision,mul_le_mul_of_nonneg_right (show (n:ℝ)≤(n:ℝ)^2 by nlinarith only [n5,sq_nonneg ((n:ℝ)-1)]) ep.le]
  have z:log (16*c*max (n:ℝ) (1/ε))=4*log 2+log c+log n+12*S:=by
    rw [sval,max_eq_right sm,one_div,one_div,log_mul (by positivity) (inv_ne_zero ep.ne'),log_mul (by norm_num) cp.ne',
      log_inv,log_inv,log_mul np.ne' ep.ne',show log 16=4*log 2 by rw [show (16:ℝ)=2^4 by norm_num,log_pow];norm_num];ring
  have nlg:=log_nonneg (show 1≤(n:ℝ) by linarith only [n5])
  have ln:=log_le_log np nc
  have lb:0≤log (16*c*max (n:ℝ) (1/ε))/log 2:=by rw [z];positivity
  have kh: (K:ℝ)≤100*S:=by
    apply (Nat.ceil_lt_add_one lb).le.trans
    suffices h:log (16*c*max (n:ℝ) (1/ε))/log 2 ≤ 100*S-1 by linarith only [h]
    rw [div_le_iff₀ (log_pos (by norm_num)),z]
    nlinarith only [l4,ns,lcS,log_two_gt_d9,log_two_lt_d9,ss,mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0≤100*S by linarith only [ss])]
  have jh: (J:ℝ)≤3000*c:=by
    have a:=Nat.ceil_lt_add_one (show 0≤2700*c by positivity);dsimp only [J];linarith only [a,c1]
  apply binomialPrice (K:=K) (J:=J) n5 nc (by linarith only [ss]) kh jh
  dsimp only [commonCap,K,J]
  push_cast
  have f:=Nat.ceil_lt_add_one (show 0≤16*(n:ℝ)*c by positivity)
  nlinarith only [f,mul_nonneg np.le cp.le]

lemma commonPrice (n:ℕ){c ε S:ℝ}(n5:5≤(n:ℝ))(nc:(n:ℝ)≤c)(ep:0<ε)
    (precision:(n:ℝ)^2*ε<1)(sval:S=log (1/((n:ℝ)*ε))/12)
    (warm:2048*(1+log (256*c))≤S):
    log (1+(commonCap n c ε:ℝ))≤64*n*(1+log (c/n)+log (1+S/n)):=by
  apply commonPriceControlled n n5 nc ep precision sval
  have cp:0<c:=by linarith only [n5,nc]
  have h:=log_le_log cp (show c≤256*c by linarith only [cp])
  have lc:=log_nonneg (show 1≤c by linarith only [n5,nc])
  linarith only [warm,h,lc]

end
end LongTails.Proofs.SeparableLogisticDimer
