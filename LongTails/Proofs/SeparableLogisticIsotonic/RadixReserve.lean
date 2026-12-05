import LongTails.Proofs.SeparableLogisticIsotonic.PoolOrbit
import LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign

namespace LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve
open LogisticRenewal.Motif CentralDesign

noncomputable def width (z C:ℝ) := 1+max 0 (Real.log (z/Real.sqrt C))/4

lemma positive (z C:ℝ): 1≤width z C := by
  unfold width;linarith only [le_max_left 0 (Real.log (z/Real.sqrt C))]

lemma zero_cost (C:ℝ) (J:ℕ): 2*cheapestRadix C J+40≤8*Real.sqrt C+8*((J:ℝ)+10)+40 := by
  have h:=cheapestRadix_le C (Nat.zero_le J)
  simp only [radixCost,Nat.zero_add,Nat.add_zero,pow_one,Nat.div_one] at h
  linarith only [h]

lemma cost {z C:ℝ} (size:10000000000≤z) (floor:2147483648*z≤C) (low:C≤z^2) :
    (2*cheapestRadix (C+5) (levels z)+40)*width z C≤100*z := by
  let J:=levels z
  let x:=z/Real.sqrt C
  let t:=width z C
  let k:=⌊Real.log x/2⌋₊
  have zp:0<z:=by linarith only [size]
  have cp:0<C:=by linarith only [size,floor]
  have sp:=Real.sqrt_pos.mpr cp
  have sq:=Real.sq_sqrt cp.le
  have s1:10≤Real.sqrt C:=by nlinarith only [sq,sp,size,floor,sq_nonneg (Real.sqrt C-10)]
  have su:Real.sqrt C≤z:=by apply (sq_le_sq₀ sp.le zp.le).mp; simpa only [sq] using low
  have sx:1≤x:=(one_le_div sp).mpr su
  have xl:=Real.log_nonneg sx
  have xp:=zero_lt_one.trans_le sx
  have xt:x*Real.sqrt C=z:=div_mul_cancel₀ _ sp.ne'
  have xz:x≤z/10:=by
    rw [le_div_iff₀ (by norm_num)];nlinarith only [xt,mul_le_mul_of_nonneg_left s1 xp.le]
  have logcap:=Real.log_le_sub_one_of_pos xp
  have tw:t=1+Real.log x/4:=by change 1+max 0 (Real.log x)/4=_;rw [max_eq_right xl]
  have tp:0<t:=by linarith only [tw,xl]
  have kt:(k:ℝ)≤Real.log x/2:=Nat.floor_le (by linarith only [xl])
  have ks:=Nat.lt_floor_add_one (Real.log x/2)
  change _<(k:ℝ)+1 at ks
  have jb:=levels_bounds (show 1≤z by linarith only [size])
  have kj:k≤J:=by exact_mod_cast (show (k:ℝ)≤(J:ℝ) by change _≤(levels z:ℝ);linarith only [kt,logcap,xz,jb.1,size])
  have hh:=cheapestRadix_le (C+5) kj
  have ge:(2:ℝ)≤Real.exp 1:=by linarith only [Real.exp_one_gt_d9]
  have pk:(2:ℝ)^k≤Real.exp (Real.log x/2):=by
    have h:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) ge k
    rw [←Real.exp_nat_mul] at h
    simp only [mul_one] at h
    exact h.trans (Real.exp_le_exp.mpr kt)
  have tt:t≤Real.exp (Real.log x/2):=by linarith only [tw,xl,Real.add_one_le_exp (Real.log x/2)]
  have timed:(2:ℝ)^k*t≤x:=by
    have h:=mul_le_mul pk tt tp.le (Real.exp_pos _).le
    rw [←Real.exp_add,show Real.log x/2+Real.log x/2=Real.log x by ring,Real.exp_log xp] at h
    exact h
  have cheapRoot:1+Real.sqrt (C+5)≤2*Real.sqrt C:=by
    have q:=Real.sq_sqrt (show 0≤C+5 by linarith only [cp])
    have r:=Real.sqrt_nonneg (C+5)
    by_contra! bad
    have h:=sq_lt_sq₀ (show 0≤2*Real.sqrt C-1 by linarith only [s1]) r |>.mpr (by linarith only [bad])
    nlinarith only [h,sq,q,s1,sq_nonneg (Real.sqrt C-1)]
  have rootPart:(2:ℝ)^k*(1+Real.sqrt (C+5))*t≤2*z:=by
    have a:=mul_le_mul timed cheapRoot (by positivity) (by positivity)
    nlinarith only [a,xt]
  let v:=(J+k)/(k+1)
  have vm:(v:ℝ)*((k:ℝ)+1)≤(J:ℝ)+(k:ℝ):=by exact_mod_cast Nat.div_mul_le_self (J+k) (k+1)
  have vt:(v:ℝ)*t≤3/2*((J:ℝ)+(k:ℝ)):=by
    have f:t≤3/2*((k:ℝ)+1):=by linarith only [tw,ks,Nat.cast_nonneg (α:=ℝ) k]
    nlinarith only [mul_le_mul_of_nonneg_left f (Nat.cast_nonneg (α:=ℝ) v),vm]
  change cheapestRadix (C+5) J≤2*(2:ℝ)^(k+1)*(1+Real.sqrt (C+5))+4*(v:ℝ)+4 at hh
  rw [pow_succ] at hh
  have account:=mul_le_mul_of_nonneg_right hh tp.le
  change (2*cheapestRadix (C+5) J+40)*t≤100*z
  have ju:(J:ℝ)≤5*z:=jb.2
  nlinarith only [account,rootPart,vt,ju,kt,logcap,xz,tw,size]
end LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve
