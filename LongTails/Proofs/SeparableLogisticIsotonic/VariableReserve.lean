import LongTails.Proofs.SeparableLogisticIsotonic.RadixReserve

namespace LongTails.Proofs.SeparableLogisticIsotonic.VariableReserve

open CentralDesign

noncomputable def linearRounds (z C:ℝ) := ⌈262144*max 1 (z^2/(2*C))⌉₊

lemma fixed {z C:ℝ} (cp:0<C) (floor:z^2≤2*C) : linearRounds z C=CentralDesign.rounds := by
  have lo:z^2/(2*C)≤1:=(div_le_one (by positivity)).mpr floor
  norm_num [linearRounds,CentralDesign.rounds,max_eq_left lo]

lemma linear_budget {z C:ℝ} (large:10000000000≤z) (floor:2147483648*z≤C) :
    let d:=(linearRounds z C:ℝ)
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

lemma linear_logarithmic {z C:ℝ} (size:1000000000000≤z) (price:z^2≤C*Real.log z) :
    2147483648*z≤C ∧ (2:ℝ)^(3*linearRounds z C+143)≤z^400000 := by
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
  change (linearRounds z C:ℝ)<_ at ceil
  have lim:(linearRounds z C:ℝ)≤131072*Real.log z+1:=by linarith only [ceil,mx]
  apply (Real.log_le_log_iff (by positivity) (pow_pos zp _)).mp
  rw [Real.log_pow,Real.log_pow];push_cast
  have mul:=mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (linearRounds z C) (α:=ℝ))
  linarith only [lim,mul,Real.log_two_lt_d9,zl]

noncomputable def rounds (z C:ℝ) := ⌈262144*max 1 (z^2/(2*C*RadixReserve.width z C))⌉₊

lemma shorter {z C:ℝ} (cp:0<C): rounds z C≤linearRounds z C := by
  apply Nat.ceil_mono
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ)≤262144)
  apply max_le_max_left
  apply div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
  exact le_mul_of_one_le_right (by positivity) (RadixReserve.positive z C)

lemma budget {z C:ℝ} (large:10000000000≤z) (floor:2147483648*z≤C) :
    let d:=(rounds z C:ℝ)
    let J:=levels z
    let c':=C-d*(C/(256*J))
    d≤z/10000 ∧ 16777216*(J:ℝ)≤C ∧ d≤128*J ∧ 1≤c' ∧
      c'+(2*LogisticRenewal.Motif.cheapestRadix (C+5) J+40)≤C := by
  intro d J c'
  have cp:0<C:=by linarith only [large,floor]
  have zp:0<z:=by linarith only [large]
  have ju:=levels_bounds (show 1≤z by linarith only [large])
  change 4*z≤(J:ℝ) ∧ (J:ℝ)≤5*z at ju
  have jp:0<(J:ℝ):=by linarith only [ju.1,zp]
  have short:d≤(linearRounds z C:ℝ):=by change (rounds z C:ℝ)≤_;exact_mod_cast shorter (z:=z) cp
  obtain ⟨lim,room,cap,safe,cost⟩:=linear_budget large floor
  have paid:=mul_le_mul_of_nonneg_right short (div_nonneg cp.le (mul_nonneg (by norm_num : (0:ℝ)≤256) jp.le))
  refine ⟨short.trans lim,room,short.trans cap,by dsimp only [c'];linarith only [paid,safe],?_⟩
  by_cases high:z^2≤2*C
  · have eq:rounds z C=linearRounds z C:=by
      apply Nat.le_antisymm (shorter cp);rw [fixed cp high];change 262144≤⌈_⌉₊
      have m:=mul_le_mul_of_nonneg_left (le_max_left 1 (z^2/(2*C*RadixReserve.width z C))) (by norm_num : (0:ℝ)≤262144)
      simp only [mul_one] at m
      have h:(262144:ℝ)≤(rounds z C:ℝ):=m.trans (Nat.le_ceil _)
      exact_mod_cast h
    have bound:=RadixReserve.zero_cost (C+5) J
    dsimp only [c',d];rw [eq];linarith only [bound,cost]
  let t:=RadixReserve.width z C
  have tp:0<t:=zero_lt_one.trans_le (RadixReserve.positive z C)
  have earned:131072*z^2≤d*C*t:=by
    have need:=Nat.le_ceil (262144*max 1 (z^2/(2*C*t)))
    change _≤d at need
    have l:=(mul_le_mul_of_nonneg_left (le_max_right 1 (z^2/(2*C*t))) (by norm_num : (0:ℝ)≤262144)).trans need
    field_simp [cp.ne',tp.ne'] at l
    linarith only [l]
  have price:=RadixReserve.cost large floor (by linarith only [le_of_not_ge high,cp])
  let P:=2*LogisticRenewal.Motif.cheapestRadix (C+5) J+40
  change P*t≤100*z at price
  have jz:=mul_le_mul_of_nonneg_right ju.2 zp.le
  have fee:P≤d*(C/(256*(J:ℝ))):=by
    rw [←mul_div_assoc,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right (a:=t) _ tp
    nlinarith only [mul_le_mul_of_nonneg_right price jp.le,earned,jz,sq_nonneg z]
  dsimp only [c'];linarith only [fee]

lemma logarithmic {z C:ℝ} (size:1000000000000≤z) (price:z^2≤C*Real.log z) :
    2147483648*z≤C ∧ (2:ℝ)^(3*rounds z C+143)≤z^400000 := by
  obtain ⟨floor,p⟩:=linear_logarithmic size price
  have cp:0<C:=by linarith only [size,floor]
  exact ⟨floor,(pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (by have := shorter (z:=z) cp;omega)).trans p⟩

lemma extended {z C:ℝ} (size:1000000000000≤z) (cp:0<C)
    (price:z^2≤C*Real.log z*(1+Real.log (Real.log z))) :
    (2:ℝ)^(3*rounds z C+143)≤z^4000000 := by
  let s:=Real.log z
  let x:=z/Real.sqrt C
  let w:=RadixReserve.width z C
  have zp:0<z:=by linarith only [size]
  have sr:=Real.sqrt_pos.mpr cp
  have xp:0<x:=div_pos zp sr
  have xx:x^2*C=z^2:=by dsimp only [x];rw [div_pow,Real.sq_sqrt cp.le,div_mul_cancel₀ _ cp.ne']
  have sl:2≤s:=by
    apply (Real.le_log_iff_exp_le zp).mpr
    have e:=pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le 2
    rw [sq,←Real.exp_add] at e;norm_num at e;linarith only [e,size]
  have wp:1≤w:=RadixReserve.positive z C
  have cr:x^2≤s*(1+Real.log s):=by
    apply le_of_mul_le_mul_right (a:=C) _ cp
    change z^2≤C*s*(1+Real.log s) at price
    linarith only [xx,price]
  have bound:x^2≤8*s*w:=by
    by_cases small:x^2≤s
    · nlinarith only [small,mul_le_mul_of_nonneg_left wp (show 0≤s by linarith only [sl]),sl]
    have bigger:=Real.log_le_log (show 0<s by linarith only [sl]) (le_of_not_ge small)
    rw [Real.log_pow] at bigger;push_cast at bigger
    have lw:Real.log x≤4*(w-1):=by
      dsimp only [w,RadixReserve.width,x];linarith only [le_max_right 0 (Real.log (z/Real.sqrt C))]
    nlinarith only [cr,mul_le_mul_of_nonneg_left (show 1+Real.log s≤8*w by linarith only [bigger,lw]) (show 0≤s by linarith only [sl])]
  have den:0<2*C*w:=mul_pos (mul_pos (by norm_num) cp) (zero_lt_one.trans_le wp)
  have frac:z^2/(2*C*w)≤4*s:=by
    rw [div_le_iff₀ den];nlinarith only [mul_le_mul_of_nonneg_right bound cp.le,xx]
  have mx:=max_le (show 1≤4*s by linarith only [sl]) frac
  have ceil:=Nat.ceil_lt_add_one (show 0≤262144*max 1 (z^2/(2*C*w)) by positivity)
  change (rounds z C:ℝ)<_ at ceil
  have d:(rounds z C:ℝ)≤1048576*s+1:=by linarith only [ceil,mx]
  apply (Real.log_le_log_iff (by positivity) (pow_pos zp _)).mp
  rw [Real.log_pow,Real.log_pow];push_cast
  have h:=mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg (rounds z C) (α:=ℝ))
  change _≤4000000*s
  linarith only [sl,d,h,Real.log_two_lt_d9]

def Fits (z C K:ℝ) (d:ℕ):Prop :=
  let J:=levels z
  let c:=C-(d:ℝ)*(C/(256*J))
  (d:ℝ)≤z/10000 ∧ 16777216*(J:ℝ)≤C ∧ (d:ℝ)≤128*J ∧ 1≤c ∧
    c+(2*LogisticRenewal.Motif.cheapestRadix (K+5) J+40)≤K

lemma direct {z C K:ℝ} (large:10000000000≤z) (floor:2147483648*z≤C)
    (margin:C+(2*LogisticRenewal.Motif.cheapestRadix (K+5) (levels z)+40)≤K):
    Fits z C K 0 := by
  have j:=(levels_bounds (show 1≤z by linarith only [large])).2
  have jp:0≤(levels z:ℝ):=Nat.cast_nonneg _
  simp only [Fits,Nat.cast_zero,zero_mul,sub_zero]
  exact ⟨by linarith only [large],by linarith only [j,floor],by linarith only [jp],by linarith only [large,floor],margin⟩

end LongTails.Proofs.SeparableLogisticIsotonic.VariableReserve
