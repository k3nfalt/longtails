import LongTails.Proofs.SeparableLogisticRelay.RelayTrancheScale
import LongTails.Proofs.SeparableLogisticRelay.AdjustableResources
namespace LogisticUniformCollision.Adjustable
open Real
noncomputable def depth (H:ℝ):=Nat.log 2 ⌊H/10^90⌋₊
noncomputable def rounds (c:ℝ):=⌊c/10^5⌋₊
lemma dice {H c:ℝ} (large:10^160≤H) (hc:H≤c):
    let j:=depth H;let T:ℝ:=2^j;let M:=rounds c
    80≤j ∧ H/(3*10^90)≤T ∧ T≤H/10^90 ∧ (M:ℝ)≤c/10^5 ∧ ⌊c*H/10^97⌋₊<M*(2^j+j+4):=by
  intro j T M
  let n:=⌊H/10^90⌋₊
  have hp:0<H:=by linarith only [large]
  have cp:0<c:=hp.trans_le hc
  have bound:(n:ℝ)≤H/10^90:=Nat.floor_le (by positivity)
  have gap:H/10^90<(n:ℝ)+1:=Nat.lt_floor_add_one _
  have huge:2^80≤n:=by exact_mod_cast (show ((2:ℝ)^80)≤n by nlinarith only [gap,large])
  have np:n≠0:=by omega
  have j0:80≤j:=(Nat.le_log_iff_pow_le (by decide) np).mpr huge
  have pw:T≤(n:ℝ):=by change (2:ℝ)^j≤n;exact_mod_cast Nat.pow_log_le_self 2 np
  have rise:(n:ℝ)<2*T:=by
    have p:n<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) n
    rw [pow_succ,mul_comm] at p;change (n:ℝ)<2*(2:ℝ)^j;exact_mod_cast p
  have tp:1≤T:=one_le_pow₀ (by norm_num)
  have t:H/(3*10^90)≤T:=by nlinarith only [rise,gap,tp]
  have m0:(M:ℝ)≤c/10^5:=Nat.floor_le (by positivity)
  have m1:c/(2*10^5)≤M:=by have u:=Nat.lt_floor_add_one (c/10^5);change c/10^5<(M:ℝ)+1 at u;linarith only [u,large,hc]
  have bound':c*H/10^97<(M:ℝ)*T:=by
    have z:=mul_le_mul m1 t (by positivity) (Nat.cast_nonneg (α:=ℝ) M)
    nlinarith only [z,mul_pos hp cp]
  have int:⌊c*H/10^97⌋₊<M*2^j:=by
    have u:((⌊c*H/10^97⌋₊:ℕ):ℝ)<(M:ℝ)*(2:ℝ)^j:=(Nat.floor_le (by positivity)).trans_lt bound'
    exact_mod_cast u
  exact ⟨j0,t,pw.trans bound,m0,int.trans_le (Nat.mul_le_mul_left _ (by omega))⟩
lemma power_budget {v H:ℝ} (pos:1≤v) (cap:(200*v)^2000≤H):
    10^160*v^30≤H ∧ 2000*log (200*v)≤log H:=by
  have vp:0<v:=zero_lt_one.trans_le pos
  have base:1≤200*v:=by linarith only [pos]
  have c1:(10:ℝ)^160*v^30≤(200*v)^2000:=by
    rw [mul_pow]
    have a:(10:ℝ)^160≤200^2000:=by
      calc _≤(200:ℝ)^80:=by norm_num
           _≤_:=pow_le_pow_right₀ (by norm_num) (by norm_num : (80:ℕ)≤2000)
    exact mul_le_mul a (pow_le_pow_right₀ pos (by norm_num : (30:ℕ)≤2000)) (by positivity) (by positivity)
  have l:=log_le_log (pow_pos (by positivity : 0<200*v) 2000) cap
  rw [log_pow] at l;norm_num only [Nat.cast_ofNat] at l
  exact ⟨c1.trans cap,l⟩
end LogisticUniformCollision.Adjustable
