import LongTails.Proofs.SeparableLogisticIsotonic.CutSecant

namespace LongTails.Proofs.SeparableLogisticIsotonic.CutBarrier

open LongTails.Algorithms.SeparableLogisticContactStep CutSecant PriceRatio

lemma barrier {t n ε H:ℝ} (size:(2:ℝ)^100≤t) (eq:t^4=Real.log n) (nn:1≤n) (ep:0<ε)
    (nh:n≤H) (cap:H≤n^2) (acc:H^2*ε=1) :
    let z:=t^4
    let C:=t^6
    ∃v,C<v ∧ v≤(2:ℝ)^86*C ∧
      t/(2^117*(1+Real.log t))≤Real.log (scale n (donor z v) ε)-Real.log (scale n v ε)+Real.log 2 := by
  intro z C
  let a:=Real.log t
  let d:=z/(1+a)
  let N:=⌈(2:ℝ)^84*C/d⌉₊
  let E:=C+N*d
  have one:1≤t:=by norm_num at size;linarith only [size]
  have t0:=zero_lt_one.trans_le one
  have zz:0<z:=pow_pos t0 _
  have cc:0<C:=pow_pos t0 _
  have a0:0≤a:=Real.log_nonneg one
  have amax:a≤t-1:=Real.log_le_sub_one_of_pos t0
  have dp:0<d:=div_pos zz (by linarith only [a0])
  have dz:d≤z:=div_le_self zz.le (by linarith only [a0])
  have zc:z≤C:=pow_le_pow_right₀ one (by decide : 4≤6)
  have b1:100000≤z:=by
    dsimp only [z]
    have bigger:t≤t^4:=by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1≤4)
    norm_num at size
    linarith only [size,bigger]
  have b2:1000*z≤C:=by
    have t2:t≤t^2:=by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1≤2)
    dsimp only [z,C];norm_num at size
    nlinarith only [mul_le_mul_of_nonneg_right (show (1000:ℝ)≤t^2 by linarith only [size,t2]) (show 0≤t^4 by positivity)]
  have debt:2^84*C≤(N:ℝ)*d:=(div_le_iff₀ dp).mp (Nat.le_ceil _)
  have top:(N:ℝ)<2^84*C/d+1:=Nat.ceil_lt_add_one (by positivity)
  have Ecap:E≤(2:ℝ)^86*C:=by
    have mu:=mul_lt_mul_of_pos_right top dp
    rw [add_mul,div_mul_cancel₀ _ dp.ne',one_mul] at mu
    dsimp only [E];nlinarith only [mu,dz,zc,cc]
  have root:z*Real.sqrt (z/C)=t^3:=by
    have value:z/C=(1/t)^2:=by dsimp [z,C];field_simp
    rw [value,Real.sqrt_sq (one_div_nonneg.mpr t0.le)]
    dsimp only [z];field_simp
  have logE:Real.log (8192*E)≤z*Real.sqrt (z/C)/2^32:=by
    rw [root]
    have Epos:0<E:=add_pos_of_pos_of_nonneg cc (mul_nonneg (Nat.cast_nonneg _) dp.le)
    have ze:=Real.log_le_log (show 0<8192*E by positivity) (mul_le_mul_of_nonneg_left Ecap (by norm_num : (0:ℝ)≤8192))
    rw [show 8192*((2:ℝ)^86*C)=2^99*C by ring,Real.log_mul (by positivity) cc.ne',Real.log_pow,show Real.log C=6*a by dsimp only [C,a];rw [Real.log_pow];norm_num] at ze
    push_cast at ze
    have t2:t≤t^2:=by simpa only [pow_one] using pow_le_pow_right₀ one (by decide : 1≤2)
    have big:2^42*t≤t^3:=by nlinarith only [mul_le_mul_of_nonneg_right (show (2:ℝ)^42≤t^2 by nlinarith only [size,t2]) t0.le]
    nlinarith only [ze,big,amax,Real.log_two_lt_d9,size]
  have dfit:d≤100*z/RadixReserve.width z C:=by
    have rt:Real.sqrt C=t^3:=by dsimp only [C];rw [show t^6=(t^3)^2 by ring,Real.sqrt_sq (by positivity)]
    have ww:RadixReserve.width z C=1+a/4:=by
      rw [RadixReserve.width,rt,show z/t^3=t by dsimp [z];field_simp,max_eq_right a0]
    dsimp only [d];rw [ww,div_le_div_iff₀ (by linarith only [a0]) (by linarith only [a0])]
    nlinarith only [mul_nonneg zz.le a0,zz]
  have N1:0<N:=Nat.ceil_pos.mpr (by positivity)
  obtain ⟨v,lower,upper,lag⟩:=witness (h:=d) (N:=N) eq b1 b2 nn ep nh cap acc dp N1 dfit
    (by change _≤E;dsimp only [E];linarith only [debt,cc]) logE
  refine ⟨v,lower,upper.trans Ecap,?_⟩
  rw [root] at lag
  let F:=Real.log (scale n (donor z v) ε)-Real.log (scale n v ε)+Real.log 2
  have Fp:0≤F:=by by_contra! neg;have bad:=mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α:=ℝ) N) neg.le;change t^3/2^31≤(N:ℝ)*F at lag;nlinarith only [lag,bad,pow_pos t0 3]
  have NF:(N:ℝ)≤2^86*t^2*(1+a):=by
    have den:C/d=t^2*(1+a):=by dsimp only [C,d,z];field_simp
    rw [mul_div_assoc,den] at top
    nlinarith only [top,sq_nonneg t,mul_nonneg (sq_nonneg t) a0,show 1≤t^2 by exact one_le_pow₀ one]
  change t/(2^117*(1+a))≤F
  apply (div_le_iff₀ (by positivity)).mpr
  apply (mul_le_mul_iff_left₀ (sq_pos_of_pos t0)).mp
  nlinarith only [lag,mul_le_mul_of_nonneg_right NF Fp]

end LongTails.Proofs.SeparableLogisticIsotonic.CutBarrier
