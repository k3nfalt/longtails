import LongTails.Proofs.SeparableLogisticFifthLowerCount

namespace LongTails.Proofs.SeparableLogisticGroupPower

lemma sample {n k L X : ℝ} (np : 1≤n) (j : ℕ) (jp : 3≤j) (jk : (j:ℝ)≤k) (xn : 0≤X)
    (xl : X≤L) (low : L≤2*Real.log (4*n)) :
    (X/(2^17*k))^j≤n/2^42 := by
  let t:=Real.log (4*n)/j
  have jr : (3:ℝ)≤j := by exact_mod_cast jp
  have jpos : 0<(j:ℝ) := by linarith only [jr]
  have kp : 0<k := jpos.trans_le jk
  have logn:=Real.log_nonneg (show 1≤4*n by linarith only [np])
  have tn : 0≤t := div_nonneg logn jpos.le
  have eq : (j:ℝ)*t=Real.log (4*n) := by dsimp only [t];field_simp
  have exp : (Real.exp t)^j=4*n := by rw [←Real.exp_nat_mul,eq,Real.exp_log (by linarith only [np])]
  have comp : 2^16*(X/(2^17*k))≤t := by
    apply (mul_le_mul_iff_left₀ (show 0<2^17*k by positivity)).mp
    rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
    nlinarith only [low,xl,mul_le_mul_of_nonneg_right jk tn,eq]
  have cmp : 2^16*(X/(2^17*k))≤Real.exp t := comp.trans (by linarith only [Real.add_one_le_exp t])
  have pc:=pow_le_pow_left₀ (by positivity : 0≤2^16*(X/(2^17*k))) cmp j
  rw [mul_pow,exp] at pc
  have big : (2:ℝ)^44≤((2:ℝ)^16)^j := by
    exact (by norm_num : (2:ℝ)^44≤((2:ℝ)^16)^3).trans (pow_le_pow_right₀ (by norm_num) jp)
  nlinarith only [pc,mul_le_mul_of_nonneg_right big (pow_nonneg (by positivity : 0≤X/(2^17*k)) j)]

lemma choose {n c k ε z a : ℝ} (n1 : 1≤n) (c1 : 1≤c) (kp : 2≤k) (ep : 0<ε) (eu : ε≤1)
    (z1 : 1≤z) (logpos : 0<Real.log (1/a))
    (bill : Real.log (1/a)≤4*(1+Real.log (4*k))*z) (j : ℕ) (jp : 3≤j) (jk : (j:ℝ)+1≤k) :
    let L:=Real.log (2/ε)
    let X:=L/z
    let v:=2^17*k*(1+Real.log (4*k))
    let M:=⌊Real.log (1/(2*n*ε))/(4000*((j:ℝ)+1)*Real.log (1/a))⌋₊
    ⌊(X/v)^j⌋₊≤max ⌊c*n/2^42⌋₊ (M^j) := by
  intro L X v M
  have np : 0<n := by linarith only [n1]
  have pos : 0<k := by linarith only [kp]
  have lp : 0≤L := Real.log_nonneg ((le_div_iff₀ ep).mpr (by linarith only [eu]))
  have zp : 0<z := by linarith only [z1]
  have xn : 0≤X := div_nonneg lp zp.le
  have lg:=Real.log_nonneg (show 1≤4*k by linarith only [kp])
  have vp : 0<v := by dsimp only [v];positivity
  have ratio : 0≤X/v := div_nonneg xn vp.le
  by_cases small : L≤2*Real.log (4*n)
  · apply (Nat.floor_le_floor ?_).trans (le_max_left _ _)
    have av : 2^17*k≤v := by dsimp only [v];nlinarith only [mul_nonneg pos.le lg]
    have f:=div_le_div_of_nonneg_left xn (show 0<2^17*k by positivity) av
    have bound:=sample (k:=k) n1 j jp (by linarith only [jk]) xn (div_le_self lp z1) small
    nlinarith only [pow_le_pow_left₀ ratio f j,bound,mul_le_mul_of_nonneg_right c1 np.le]
  by_cases tiny : X/v<1
  · have power : (X/v)^j<1 := pow_lt_one₀ ratio tiny (by omega)
    rw [Nat.floor_eq_zero.mpr power];exact Nat.zero_le _
  have one : 1≤X/v := le_of_not_gt tiny
  let D:=4000*((j:ℝ)+1)*Real.log (1/a)
  have dp : 0<D := by dsimp only [D];positivity
  have id : L=Real.log (1/(2*n*ε))+Real.log (4*n) := by
    dsimp only [L];rw [←Real.log_mul (by positivity) (by positivity)];congr 1;field_simp;ring
  have zl : X*z=L := div_mul_cancel₀ _ zp.ne'
  have big : 2*D≤v*z/2 := by
    have charge:=mul_le_mul jk bill logpos.le pos.le
    dsimp only [D,v]
    nlinarith only [charge,mul_nonneg (mul_nonneg pos.le (by linarith only [lg] : 0≤1+Real.log (4*k))) zp.le]
  have scale : (X/v)*v=X := div_mul_cancel₀ _ vp.ne'
  have qty : 2*(X/v)≤Real.log (1/(2*n*ε))/D := (le_div_iff₀ dp).mpr (by
    have h:=mul_le_mul_of_nonneg_right big ratio
    nlinarith only [h,id,le_of_not_ge small,zl,congrArg (fun y:ℝ=>y*z) scale])
  have lim:=Nat.lt_floor_add_one (Real.log (1/(2*n*ε))/D)
  change _<(M:ℝ)+1 at lim
  have ok : X/v≤(M:ℝ) := by linarith only [qty,lim,one]
  apply le_trans _ (le_max_right _ _)
  have h:=pow_le_pow_left₀ ratio ok j
  exact Nat.floor_le_of_le (by simpa only [Nat.cast_pow] using h)

end LongTails.Proofs.SeparableLogisticGroupPower
