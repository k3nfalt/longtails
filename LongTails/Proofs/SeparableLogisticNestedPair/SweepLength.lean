import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticNestedPair

noncomputable def sweepLength (c : ℝ) := ⌈9*c/5⌉₊

lemma lengthWindow {c K : ℝ} (hc : 1000≤c) (kp : 0<K) (price : 1≤c*K ∧ c*K≤101/100) :
    let J := sweepLength c
    9*c/5≤(J:ℝ) ∧ (1:ℝ)/2048 ≤ ((1-2*K)^2)^J ∧ ((1-2*K)^2)^J ≤ 1/1024 := by
  intro J
  have cp : 0<c := by linarith
  have ku : K≤1/500 := by linarith only [mul_le_mul_of_nonneg_right hc kp.le,price.2]
  have q : 0<1-2*K := by linarith
  have lower : 9*c/5≤(J:ℝ) := Nat.le_ceil _
  have upper : (J:ℝ)<9*c/5+1 := Nat.ceil_lt_add_one (by positivity : 0≤9*c/5)
  have jk0 : (9:ℝ)/5≤J*K := by nlinarith only [mul_le_mul_of_nonneg_right lower kp.le,price.1]
  have jk1 : (J:ℝ)*K ≤ 183/100 := by nlinarith only [mul_le_mul_of_nonneg_right upper.le kp.le,price.2,ku]
  have ll : -(41/20)*K ≤ Real.log (1-2*K) := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos q)
    rw [le_sub_comm,inv_eq_one_div,div_le_iff₀ q]
    nlinarith only [mul_le_mul_of_nonneg_right ku kp.le,kp.le]
  have lu := Real.log_le_sub_one_of_pos q
  have pos := pow_pos (sq_pos_of_pos q) J
  have L : Real.log (((1-2*K)^2)^J)=(J:ℝ)*(2*Real.log (1-2*K)) := by
    rw [Real.log_pow,Real.log_pow];norm_num
  refine ⟨lower,?_,?_⟩
  · apply (Real.log_le_log_iff (by norm_num) pos).mp
    rw [show (2048:ℝ)=2^11 by norm_num,one_div,Real.log_inv,L,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [Real.log_two_gt_d9,mul_le_mul_of_nonneg_left ll (Nat.cast_nonneg J (α:=ℝ)),jk1]
  · apply (Real.log_le_log_iff pos (by norm_num)).mp
    rw [show (1024:ℝ)=2^10 by norm_num,one_div,Real.log_inv,L,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    nlinarith only [Real.log_two_lt_d9,mul_le_mul_of_nonneg_left lu (Nat.cast_nonneg J (α:=ℝ)),jk0]

lemma closePrice {c K A v : ℝ} (hc : 1000≤c) (kp : 0<K) (ku : K≤4/c)
    (fee : 0≤A ∧ A≤c/1000) (vsmall : v^2≤1)
    (cal : 1/K+A/(1-K*v^2)=c) : 1≤c*K ∧ c*K≤101/100 := by
  have cp : 0<c := by linarith
  have kk : K≤1/100 := ku.trans ((div_le_iff₀ cp).mpr (by linarith))
  have vs := mul_le_mul_of_nonneg_left vsmall kp.le
  have den : 1/2≤1-K*v^2 := by linarith only [vs,kk]
  have dp : 0<1-K*v^2 := by linarith
  have cal' := congrArg (fun x : ℝ => x*K) cal
  have term : (1/K)*K=1 := one_div_mul_cancel kp.ne'
  change (1/K+A/(1-K*v^2))*K=c*K at cal'
  rw [add_mul,term] at cal'
  have Ak : A*K ≤ 4/1000 := by
    have u := mul_le_mul_of_nonneg_right fee.2 kp.le
    nlinarith only [u,(le_div_iff₀ cp).mp ku]
  have pu : A/(1-K*v^2)*K≤1/100 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ dp]
    linarith only [den,Ak]
  have pn := mul_nonneg (div_nonneg fee.1 dp.le) kp.le
  constructor <;> linarith only [cal',pu,pn]

end LongTails.Proofs.SeparableLogisticNestedPair
