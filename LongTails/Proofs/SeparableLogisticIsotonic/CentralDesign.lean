import LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign

open CentralUnits

noncomputable def levels (z:ℝ) := ⌈4*z⌉₊
def rounds : ℕ := 262144

lemma levels_bounds {z:ℝ} (large:1≤z) : 4*z≤(levels z:ℝ) ∧ (levels z:ℝ)≤5*z := by
  have h:=Nat.ceil_lt_add_one (show 0≤4*z by linarith only [large])
  exact ⟨Nat.le_ceil _,by change (⌈4*z⌉₊:ℝ)≤_;linarith only [h,large]⟩

lemma slack {z C:ℝ} (large:1000000000≤z) (floor:z^2≤2*C) (price:C≤2*z^2) :
    let J:=(levels z:ℝ)
    let c':=C-(rounds:ℝ)*(C/(256*J))
    16777216*J≤C ∧ (rounds:ℝ)≤128*J ∧ 1≤c' ∧
      c'+(8*Real.sqrt (C+5)+8*(J+10)+40)≤C := by
  intro J c'
  have z1:1≤z:=by linarith
  obtain ⟨jl,ju⟩:=levels_bounds z1
  change 4*z≤J at jl;change J≤5*z at ju
  have jp:0<J:=by linarith
  have c1:1≤C:=by nlinarith only [floor,large,sq_nonneg (z-1)]
  have r:(rounds:ℝ)=262144:=by norm_num [rounds]
  have cap:Real.sqrt (C+5)≤2*z:=by
    have eq:=Real.sq_sqrt (show 0≤C+5 by linarith)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith : 0≤2*z)).mp
    nlinarith only [eq,price,show 1≤z^2 by exact one_le_pow₀ z1,
      show 4≤z^2 by nlinarith only [sq_nonneg (z-2),large]]
  have jp':0<256*J:=by positivity
  have sl:C/(256*J)≥z/2560:=by
    apply (le_div_iff₀ jp').mpr
    nlinarith only [mul_le_mul_of_nonneg_right ju (zero_le_one.trans z1),floor]
  have back:(rounds:ℝ)≤128*J:=by rw [r];linarith
  have max':(rounds:ℝ)*(C/(256*J))≤C/2:=by
    calc
      _ ≤ (128*J)*(C/(256*J)):=mul_le_mul_of_nonneg_right back (by positivity)
      _ = C/2:=by field_simp;ring
  dsimp only [c']
  refine ⟨?_,back,?_,?_⟩
  · nlinarith only [floor,ju,large,mul_nonneg (show 0≤z-1000000000 by linarith) (show 0≤z by linarith)]
  · nlinarith only [max',floor,large,sq_nonneg (z-1)]
  · rw [r];linarith only [sl,cap,ju,large]

lemma range {z h C:ℝ} (large:100000000≤z) (hp:0<h) (cp:0<C)
    (logcap:Real.log C≤z/100) (bound:Real.log h≤19/10*z) :
    (2:ℝ)^rounds*(131072*h*C)<(2:ℝ)^(levels z) := by
  have ju:4*z≤(levels z:ℝ):=(levels_bounds (by linarith : 1≤z)).1
  have lb:1/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have ub:Real.log 2≤1:=by linarith only [Real.log_two_lt_d9]
  have constant:Real.log 131072≤17:=by rw [show (131072:ℝ)=2^17 by norm_num,Real.log_pow];push_cast;linarith only [ub]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) cp.ne',
    Real.log_mul (by norm_num : (131072:ℝ)≠0) hp.ne',Real.log_pow,Real.log_pow]
  have cost:(rounds:ℝ)*Real.log 2≤262144:=by dsimp [rounds];linarith only [ub]
  have enough:=mul_le_mul ju lb (by norm_num : (0:ℝ)≤1/2) (Nat.cast_nonneg _)
  linarith only [enough,cost,constant,logcap,bound,large]

lemma loss_poly {z C:ℝ} (large:100000000≤z) (cp:0≤C) (price:C≤2*z^2) :
    let V:=(64*(levels z:ℝ))^rounds*(2*((2:ℝ)^rounds*(262144*C*z^32)))
    V≤z^800000 ∧ (16*V*C)^2≤z^1700000 := by
  generalize hd: rounds=d
  have hd':d≤262144:=by rw [←hd];exact le_rfl
  clear hd
  generalize hm:(800000:ℕ)=m
  intro V
  have z1:1≤z:=by linarith
  have zn:=zero_le_one.trans z1
  have z2:2≤z:=by linarith only [large]
  have z16:16≤z:=by linarith only [large]
  have ju:=(levels_bounds z1).2
  have C3:C≤z^3:=price.trans (by nlinarith only [mul_nonneg (show 0≤z-2 by linarith) (sq_nonneg z)])
  have B:64*(levels z:ℝ)≤z^2:=by nlinarith only [ju,mul_nonneg (show 0≤z-320 by linarith) zn]
  have core:262144*C*z^32≤z^36:=by
    calc
      _ ≤ z*z^3*z^32:=by gcongr; linarith only [large]
      _ = z^36:=by ring
  have pow:(64*(levels z:ℝ))^d≤(z^2)^d:=pow_le_pow_left₀ (by positivity) B _
  have lo : (2:ℝ)^d≤z^d:=pow_le_pow_left₀ (by norm_num) (by linarith) _
  have vcap:V≤z^m:=by
    calc
      _ ≤ (z^2)^d*(z*(z^d*z^36)):=by dsimp only [V];gcongr
      _ = z^((2*d)+(1+(d+36))):=by rw [←pow_mul,pow_add z (2*d),pow_add z 1,pow_add z d,pow_one]
      _ ≤ _:=pow_le_pow_right₀ z1 (by omega)
  refine ⟨vcap,?_⟩
  have v0:0≤V:=by dsimp [V];positivity
  have bound:16*V*C≤z^(m+4):=by
    calc
      _ ≤ z*z^m*z^3:=by gcongr
      _ = z^(m+4):=by rw [show m+4=1+m+3 by omega,pow_add,pow_add,pow_one]
  calc
    _ ≤ (z^(m+4))^2:=pow_le_pow_left₀ (by positivity) bound _
    _ = z^((m+4)*2):=(pow_mul ..).symm
    _ ≤ _:=pow_le_pow_right₀ z1 (by omega)

end LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign
