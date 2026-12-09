import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace LongTails.Proofs.SeparableLogisticExtremeMargin.Cold
lemma pitch {y A : ℝ} (p : ℕ) (hy : 1≤y) (hA : (p:ℝ)≤A) :
    y^p*Real.exp (-(A*y))≤Real.exp (-A) := by
  have pow : Real.exp ((p:ℝ)*Real.log y)=y^p := by rw [Real.exp_nat_mul,Real.exp_log (by linarith)]
  rw [←pow,←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_le_sub_one_of_pos (show 0<y by linarith only [hy])
  nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg p),mul_nonneg (sub_nonneg.mpr hA) (sub_nonneg.mpr hy)]

lemma local_room {h A g : ℝ} (hh : 2≤h) (hg : 0<g) (hg' : g≤1)
    (hs : 2000*Real.log h≤A/2^30) :
    h^2*Real.exp (-(A/2^30))≤1/h^130 ∧
    h^2*(1/g)^2*Real.exp (-(A/(2^30*g)))≤1/h^130 := by
  have hp : 0<h := by linarith only [hh]
  have h1 : 1≤h := by linarith only [hh]
  have log2 : (1/2:ℝ)≤Real.log h := le_trans (by
    have H := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    norm_num at H;linarith only [H]) (Real.log_le_log (by norm_num) hh)
  have e : Real.exp (132*Real.log h)=h^132 := by
    convert Real.exp_nat_mul (Real.log h) 132 using 1; rw [Real.exp_log hp]
  have H := Real.exp_le_exp.mpr (show 132*Real.log h≤A/2^30 by nlinarith only [hs,log2])
  rw [e] at H
  have right : h^2*Real.exp (-(A/2^30))≤1/h^130 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_div_iff₀ (Real.exp_pos _) (pow_pos hp _),one_mul];nlinarith only [H]
  refine ⟨right,?_⟩
  have z := pitch (A:=A/2^30) 2 ((one_le_div hg).mpr hg') (by norm_num;linarith only [hs,log2])
  rw [show A/2^30*(1/g)=A/(2^30*g) by field_simp] at z
  calc _ ≤ h^2*Real.exp (-(A/2^30)) := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left z (sq_nonneg h)
       _ ≤ _ := right

end LongTails.Proofs.SeparableLogisticExtremeMargin.Cold
