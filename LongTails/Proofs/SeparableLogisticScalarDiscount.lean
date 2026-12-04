import LongTails.Proofs.SeparableLogisticScalarProjection
import Mathlib.Analysis.Complex.ExponentialBounds

namespace LongTails.Proofs.SeparableLogisticScalarDiscount

open LogisticRenewal.Isotonic

variable {ι:Type*} [Fintype ι] [Preorder ι]

lemma high {y x p:ℝ} (yp:4≤y) (xp:0≤x) (pp:1≤p) (pu:p≤2) :
    (p-1)*y^2/16≤(x-y)^2+contact x-contact (x^p) := by
  have gain:=stretch_pay pp xp
  by_cases bad:x≤3*y/4
  · have e:=mul_self_le_mul_self (show 0≤y/4 by linarith) (show y/4≤y-x by linarith)
    nlinarith only [gain,e,mul_le_mul_of_nonneg_right pu (sq_nonneg y)]
  · have low:3≤x:=by linarith
    have positive:0<x:=by linarith
    have logx:1≤Real.log x := by rw [←Real.exp_le_exp,Real.exp_log positive];linarith only [low,Real.exp_one_lt_d9]
    have pow:x+x*(p-1)≤x^p := by
      have id:x^p=x*Real.exp (Real.log x*(p-1)):=by
        calc
          x^p=x^((1:ℝ)+(p-1)):=by congr 1;ring
          _=x*Real.exp (Real.log x*(p-1)):=by rw [Real.rpow_add positive,Real.rpow_one,Real.rpow_def_of_pos positive]
      rw [id]
      nlinarith only [mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log x*(p-1))) xp,
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right logx (sub_nonneg.mpr pp)) xp]
    have f:x≤x^p:=Real.self_le_rpow_of_one_le (by linarith) pp
    have sqgain: x^2*(p-1)≤(x^p-1)^2-(x-1)^2 := by
      have step:x*(p-1)≤x^p-x:=by linarith
      have mul:=mul_le_mul step (show x≤x^p+x-2 by linarith) xp (sub_nonneg.mpr f)
      nlinarith only [mul]
    have xy:y/2≤x:=by linarith
    have pow2:=mul_self_le_mul_self (show 0≤y/2 by linarith) xy
    dsimp only [contact]
    nlinarith only [sqgain,mul_le_mul_of_nonneg_right pow2 (sub_nonneg.mpr pp),
      mul_nonneg (sub_nonneg.mpr pp) (sq_nonneg y),sq_nonneg (x-y)]

lemma stretch_gain (a t z:ι→ℝ) (an:∀i,0≤a i) (tn:∀i,0≤t i) (tm:Monotone t)
    (best:∀u:ι→ℝ,(∀i,0≤u i)→Monotone u→charge a u≤charge a t)
    (zn:∀i,0≤z i) (zm:Monotone z) {p:ℝ} (pp:1≤p) (pu:p≤2) :
    charge (fun i=>a i^p) z + ((p-1)/16)*(∑i,if 4≤a i*t i then (a i*t i)^2 else 0)≤charge a t := by
  let u:=fun i=>(z i)^(p⁻¹)
  have un i:0≤u i:=Real.rpow_nonneg (zn _) _
  have pos:0<p:=by linarith
  have um:Monotone u:=fun i j ij=>Real.rpow_le_rpow (zn _) (zm ij) (inv_nonneg.mpr pos.le)
  have orign:=projected a t u tn tm un um best
  have id i:(u i*a i)^p=z i*a i^p := by
    rw [Real.mul_rpow (un i) (an i),show (u i)^p=z i by dsimp [u];rw [←Real.rpow_mul (zn _),inv_mul_cancel₀ pos.ne',Real.rpow_one]]
  have point (i:ι):contact (z i*a i^p)+((p-1)/16)*(if 4≤a i*t i then (a i*t i)^2 else 0)≤
      contact (u i*a i)+(a i*(u i-t i))^2 := by
    rw [←id]
    split
    next h=>nlinarith only [high h (mul_nonneg (un i) (an i)) pp pu]
    next h=>nlinarith only [stretch_pay pp (mul_nonneg (un i) (an i)),sq_nonneg (a i*(u i-t i))]
  apply le_trans _ orign
  simp only [charge,Finset.mul_sum,←Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _=>point i)

end LongTails.Proofs.SeparableLogisticScalarDiscount
