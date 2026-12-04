import LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign

namespace LongTails.Proofs.SeparableLogisticIsotonic.VariableReserve

open CentralDesign

noncomputable def rounds (z C:ℝ) := ⌈262144*max 1 (z^2/(2*C))⌉₊

lemma fixed {z C:ℝ} (cp:0<C) (floor:z^2≤2*C) : rounds z C=CentralDesign.rounds := by
  have lo:z^2/(2*C)≤1:=(div_le_one (by positivity)).mpr floor
  norm_num [rounds,CentralDesign.rounds,max_eq_left lo]

lemma budget {z C:ℝ} (large:10000000000≤z) (floor:2147483648*z≤C) :
    let d:=(rounds z C:ℝ)
    let J:=(levels z:ℝ)
    let c':=C-d*(C/(256*J))
    d≤z/10000 ∧ 16777216*J≤C ∧ d≤128*J ∧ 1≤c' ∧
      c'+(8*Real.sqrt (C+5)+8*(J+10)+40)≤C := by
  intro d J c'
  have z1:1≤z:=by linarith only [large]
  have zp:=zero_lt_one.trans_le z1
  have cp:0<C:=by linarith only [floor,zp]
  have j:=levels_bounds z1
  change 4*z≤J ∧ J≤5*z at j
  have jp:0<J:=by linarith only [j.1,zp]
  have mx:262144*max 1 (z^2/(2*C))≤z/16384+262144:=by
    rcases le_total (z^2/(2*C)) 1 with small|big
    · rw [max_eq_left small];linarith only [zp]
    · rw [max_eq_right big]
      have ratio:z^2/(2*C)≤z/(4294967296:ℝ):=by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith only [mul_le_mul_of_nonneg_right floor zp.le]
      linarith only [ratio]
  have dd:d≤z/10000:=by
    have ceil:=Nat.ceil_lt_add_one (show 0≤262144*max 1 (z^2/(2*C)) by positivity)
    change d<_ at ceil
    linarith only [ceil,mx,large]
  by_cases above:z^2≤2*C
  · have prior:=CentralDesign.slack (by linarith only [large] : 1000000000≤z) above
    exact ⟨dd,by simpa only [d,c',J,fixed cp above] using prior⟩
  have cz:C≤z^2:=by linarith only [le_of_not_ge above,cp]
  have r : Real.sqrt (C+5)≤2*z:=by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity : 0≤2*z)).mp
    rw [Real.sq_sqrt (by linarith only [cp] : 0≤C+5)]
    nlinarith only [cz,large,sq_nonneg (z-2)]
  have need:=Nat.le_ceil (262144*max 1 (z^2/(2*C)))
  change _≤d at need
  have earned:131072*z^2≤d*C:=by
    have l:= (mul_le_mul_of_nonneg_left (le_max_right 1 (z^2/(2*C))) (by norm_num : (0:ℝ)≤262144)).trans need
    field_simp [cp.ne'] at l
    linarith only [l]
  have gain:100*z≤d*(C/(256*J)):=by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    nlinarith only [earned,mul_le_mul_of_nonneg_right j.2 zp.le,sq_nonneg z]
  have dm:d≤128*J:=by linarith only [dd,j.1,zp]
  have lim:d*(C/(256*J))≤C/2:=by
    calc
      _ ≤ (128*J)*(C/(256*J)):=mul_le_mul_of_nonneg_right dm (by positivity)
      _ = C/2:=by field_simp;ring
  dsimp only [c']
  exact ⟨dd,by linarith only [floor,j.2,zp],dm,by linarith only [lim,large,floor],
    by linarith only [gain,r,j.2,large]⟩

lemma logarithmic {z C:ℝ} (size:1000000000000≤z) (price:z^2≤C*Real.log z) :
    2147483648*z≤C ∧ (2:ℝ)^(3*rounds z C+143)≤z^400000 := by
  have zp:0<z:=by linarith only [size]
  have gp:0<(1000000000000:ℝ):=by norm_num
  have zl:2≤Real.log z:=by
    apply (Real.le_log_iff_exp_le zp).mpr
    have e2:=pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    rw [sq,←Real.exp_add] at e2
    norm_num at e2;linarith only [e2,size]
  have lp:0<Real.log z:=by linarith only [zl]
  have bound:Real.log (1000000000000:ℝ)≤40:=by
    have l:=Real.log_le_log gp (show (1000000000000:ℝ)≤2^40 by norm_num)
    rw [Real.log_pow] at l;push_cast at l;linarith only [l,Real.log_two_lt_d9]
  have ratio:=Real.log_le_sub_one_of_pos (div_pos zp gp)
  rw [Real.log_div zp.ne' gp.ne'] at ratio
  have scale:2147483648*Real.log z≤z:=by linarith only [ratio,bound,size]
  have floor:2147483648*z≤C:=by
    apply le_of_mul_le_mul_right (a:=Real.log z) _ lp
    nlinarith only [price,mul_le_mul_of_nonneg_right scale zp.le]
  have cp:0<C:=by linarith only [floor,zp]
  refine ⟨floor,?_⟩
  have div:z^2/(2*C)≤Real.log z/2:=by
    rw [div_le_iff₀ (by positivity)];nlinarith only [price]
  have mx:max 1 (z^2/(2*C))≤Real.log z/2:=max_le (by linarith only [zl]) div
  have ceil:=Nat.ceil_lt_add_one (show 0≤262144*max 1 (z^2/(2*C)) by positivity)
  change (rounds z C:ℝ)<_ at ceil
  have lim:(rounds z C:ℝ)≤131072*Real.log z+1:=by linarith only [ceil,mx]
  apply (Real.log_le_log_iff (by positivity) (pow_pos zp _)).mp
  rw [Real.log_pow,Real.log_pow];push_cast
  have mul:=mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (rounds z C) (α:=ℝ))
  linarith only [lim,mul,Real.log_two_lt_d9,zl]

end LongTails.Proofs.SeparableLogisticIsotonic.VariableReserve
