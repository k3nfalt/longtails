import LongTails.Proofs.SeparableLogisticRelay.RelayCycleScale
import Mathlib.Data.Nat.Log
namespace LogisticUniformRelay
open Real Set
lemma pick {B c H:ℝ} (hp:2^120≤H) (low:H≤B) (big:10^25*B≤c):
    let n:=⌊H/10^6⌋₊;let j:=Nat.log 2 n;let M:=⌊c/10000⌋₊
    80≤j ∧ 10^6*(2:ℝ)^j≤B ∧ (M:ℝ)≤c/10000 ∧ ⌊c*H/10^12⌋₊≤M*2^j ∧ 3*(1+100*(2:ℝ)^j)<H^2:=by
  intro n j M
  have pos:0<H:=by linarith only [hp,show (1:ℝ)≤2^120 by norm_num]
  have cp:0<c:=by linarith only [big,low,pos]
  have bound:(n:ℝ)≤H/10^6:=Nat.floor_le (by positivity)
  have gap:H/10^6<(n:ℝ)+1:=Nat.lt_floor_add_one _
  have huge:2^80≤n:=by exact_mod_cast (show ((2:ℝ)^80)≤n by nlinarith only [gap,hp])
  have nn:n≠0:=by omega
  have j0:80≤j:=(Nat.le_log_iff_pow_le (by decide) nn).mpr huge
  have pw:(2:ℝ)^j≤(n:ℝ):=by exact_mod_cast Nat.pow_log_le_self 2 nn
  have rise:(n:ℝ)<2*(2:ℝ)^j:=by
    have p:n<2^(j+1):=Nat.lt_pow_succ_log_self (by decide) n
    rw [pow_succ,mul_comm] at p;exact_mod_cast p
  have posH:(2:ℝ)^j≥1:=one_le_pow₀ (by norm_num)
  have t:H/(3*10^6)≤(2:ℝ)^j:=by nlinarith only [rise,gap,posH]
  have m0:(M:ℝ)≤c/10000:=Nat.floor_le (by positivity)
  have mlo:c/20000≤M:=by
    have u:=Nat.lt_floor_add_one (c/10000)
    change c/10000<(M:ℝ)+1 at u
    nlinarith only [u,big,low,hp]
  have th:=mul_le_mul mlo t (by positivity) (Nat.cast_nonneg (α:=ℝ) M)
  have lower:c*H/10^12≤(M:ℝ)*(2:ℝ)^j:=by nlinarith only [th,mul_nonneg cp.le pos.le]
  have rounded:⌊c*H/10^12⌋₊≤M*2^j:=by
    have z:=((Nat.floor_le (show 0≤c*H/10^12 by positivity))).trans lower
    exact_mod_cast z
  have mag:100≤H:=by nlinarith only [hp]
  refine ⟨j0,by linarith only [pw,bound,low],m0,rounded,?_⟩
  nlinarith only [pw,bound,mag,mul_nonneg pos.le (show 0≤H-100 by linarith only [mag])]
end LogisticUniformRelay
