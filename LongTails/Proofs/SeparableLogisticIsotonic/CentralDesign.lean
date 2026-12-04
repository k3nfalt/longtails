import LongTails.Proofs.SeparableLogisticIsotonic.CentralUnits

namespace LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign

open CentralUnits

noncomputable def levels (z:ℝ) := ⌈4*z⌉₊
def rounds : ℕ := 262144

lemma levels_bounds {z:ℝ} (large:1≤z) : 4*z≤(levels z:ℝ) ∧ (levels z:ℝ)≤5*z := by
  have h:=Nat.ceil_lt_add_one (show 0≤4*z by linarith only [large])
  exact ⟨Nat.le_ceil _,by change (⌈4*z⌉₊:ℝ)≤_;linarith only [h,large]⟩

lemma slack {z C : ℝ} (large : 1000000000 ≤ z) (floor : z^2 ≤ 2*C) :
    let J := (levels z : ℝ)
    let d := (rounds : ℝ)
    let c := C-d*(C/(256*J))
    16777216*J ≤ C ∧ d ≤ 128*J ∧ 1 ≤ c ∧
      c+(8*Real.sqrt (C+5)+8*(J+10)+40) ≤ C := by
  intro J d c
  have zp : 0 < z := by linarith only [large]
  have z1 : 1 ≤ z := by linarith only [large]
  obtain ⟨jl,ju⟩ := levels_bounds z1
  change 4*z ≤ J at jl
  change J ≤ 5*z at ju
  have jp : 0 < J := by linarith only [jl,zp]
  have c5 : 5 ≤ C := by nlinarith only [large,floor,sq_nonneg (z-1)]
  have cpos : 0 < C := by linarith only [c5]
  have dr : d = 262144 := by norm_num [d, rounds]
  have count : d ≤ 128*J := by rw [dr]; linarith only [jl,large]
  have cap : d*(C/(256*J)) ≤ C/2 := by
    calc
      _ ≤ (128*J)*(C/(256*J)) := mul_le_mul_of_nonneg_right count (by positivity)
      _ = C/2 := by field_simp; ring
  have sq : (Real.sqrt (C+5))^2 = C+5 := Real.sq_sqrt (by linarith only [c5])
  have sqrt_bound : Real.sqrt (C+5)*z ≤ 2*C := by
    apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) zp.le) (by positivity : 0≤2*C)).mp
    rw [mul_pow,sq]
    nlinarith only [mul_le_mul (show C+5≤2*C by linarith only [c5]) floor
      (sq_nonneg z) (show 0≤2*C by positivity)]
  have sqrtJ := mul_le_mul_of_nonneg_left ju (Real.sqrt_nonneg (C+5))
  have j2 := pow_le_pow_left₀ jp.le ju 2
  have linear : 120*J ≤ 10*C := by
    nlinarith only [ju,floor,mul_nonneg (show 0≤z-120 by linarith only [large]) zp.le]
  have fee : (8*Real.sqrt (C+5)+8*(J+10)+40)*(256*J) ≤ d*C := by
    rw [dr]
    nlinarith only [sqrt_bound,sqrtJ,j2,floor,linear,cpos]
  have bound : 8*Real.sqrt (C+5)+8*(J+10)+40 ≤ d*(C/(256*J)) := by
    rw [←mul_div_assoc]
    exact (le_div_iff₀ (by positivity)).mpr fee
  refine ⟨?_,count,?_,?_⟩
  · nlinarith only [floor,ju,large,mul_nonneg (show 0≤z-1000000000 by linarith only [large]) zp.le]
  · dsimp only [c]; linarith only [cap,c5]
  · dsimp only [c]; linarith only [bound]

lemma range {z h C:ℝ} {d:ℕ} (large:100000000≤z) (hp:0<h) (cp:0<C)
    (hd:(d:ℝ)≤z/10000) (logcap:Real.log C≤z/100) (hh:Real.log h≤19/10*z) :
    (2:ℝ)^d*(131072*h*C)<(2:ℝ)^(levels z) := by
  have ju:4*z≤(levels z:ℝ):=(levels_bounds (by linarith only [large])).1
  have lb:1/2≤Real.log 2:=by linarith only [Real.log_two_gt_d9]
  have ub:Real.log 2≤1:=by linarith only [Real.log_two_lt_d9]
  have cn:Real.log 131072≤17:=by rw [show (131072:ℝ)=2^17 by norm_num,Real.log_pow];push_cast;linarith only [ub]
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) cp.ne',
    Real.log_mul (by norm_num : (131072:ℝ)≠0) hp.ne',Real.log_pow,Real.log_pow]
  have cost:=mul_le_mul_of_nonneg_left ub (Nat.cast_nonneg d : (0:ℝ)≤d)
  have enough:=mul_le_mul ju lb (by norm_num : (0:ℝ)≤1/2) (Nat.cast_nonneg _)
  linarith only [enough,cost,hd,cn,logcap,hh,large]
end LongTails.Proofs.SeparableLogisticIsotonic.CentralDesign
