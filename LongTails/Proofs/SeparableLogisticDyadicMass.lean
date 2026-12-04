import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LongTails.Proofs.SeparableLogisticDyadicMass

noncomputable def truncated (z x : ℝ) := if x ≤ z then x else 0

noncomputable def cost (z x : ℝ) := if x ≤ z then 3*x^2/z else z

noncomputable def fold (rate : ℝ) (f : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0,_ => 0
  | k+1,z => f z + rate*fold rate f k (z/2)

noncomputable def profit (rate : ℝ) (k : ℕ) (z x : ℝ) :=
  x+(rate-1)*fold rate (fun a => truncated a x) k z

lemma cold {z x rate : ℝ} (hz : 0 < z) (hx : z<x) (hrate : 0 ≤ rate) (hrate' : rate ≤ 3/2) (k : ℕ) :
    fold rate (fun a => cost a x) k z ≤ 4*z ∧ profit rate k z x=x := by
  induction k generalizing z with
  | zero => simp [fold,profit,hz.le]
  | succ k ih =>
    obtain ⟨he,hp⟩ := ih (half_pos hz) (by linarith)
    constructor
    · rw [fold,show cost z x=z from ite_eq_right hx.not_ge]
      nlinarith only [mul_le_mul_of_nonneg_left he hrate,mul_le_mul_of_nonneg_right hrate' hz.le]
    · unfold profit at hp ⊢
      rw [fold,truncated,ite_eq_right hx.not_ge,zero_add]
      linear_combination rate*hp

lemma estimate {z x rate : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hrate : 1 ≤ rate) (hrate' : rate ≤ 3/2) (k : ℕ) :
    fold rate (fun a => cost a x) k z+(if x ≤ z then 3*x^2/z else 0) ≤ 12*profit rate k z x := by
  have hrpos : 0 ≤ rate := by linarith only [hrate]
  by_cases h : x ≤ z
  · rw [ite_eq_left h]
    have hr : 3*x^2/z ≤ 3*x := (div_le_iff₀ hz).mpr (by nlinarith only [mul_le_mul_of_nonneg_left h hx])
    induction k generalizing z with
    | zero => simp only [fold,zero_add,profit,mul_zero,add_zero]; linarith
    | succ k ih =>
      have hprofit : profit rate (k+1) z x=rate*profit rate k (z/2) x := by
        simp only [profit,fold,truncated,ite_eq_left h]; ring
      rw [hprofit,fold,show cost z x=3*x^2/z from ite_eq_left h]
      by_cases h' : x ≤ z/2
      · have hr' : 3*x^2/(z/2) ≤ 3*x := (div_le_iff₀ (half_pos hz)).mpr
          (by nlinarith only [mul_le_mul_of_nonneg_left h' hx])
        have hi := mul_le_mul_of_nonneg_left (ih (half_pos hz) h' hr') hrpos
        have hpos := mul_le_mul_of_nonneg_right hrate (show 0 ≤ 3*x^2/z by positivity)
        rw [show 3*x^2/(z/2)=2*(3*x^2/z) by ring] at hi
        linear_combination hi + 2*hpos
      · obtain ⟨he,hp⟩ := cold (half_pos hz) (lt_of_not_ge h') hrpos hrate' k
        rw [hp]
        have hf := mul_le_mul_of_nonneg_left he hrpos
        have hz' := mul_le_mul_of_nonneg_left (le_of_not_ge h') hrpos
        have hxr := mul_le_mul_of_nonneg_right hrate hx
        linear_combination 2*hr + hf + 4*hz' + 6*hxr + 2*(mul_nonneg hrpos hx)
  · rw [ite_eq_right h,add_zero]
    obtain ⟨he,hp⟩ := cold hz (lt_of_not_ge h) hrpos hrate' k
    rw [hp]; linarith only [he,le_of_not_ge h,hx]

lemma minimum {z x m rate : ℝ} (hm : 0 ≤ m) (hx : m ≤ x) (hrate : 1 ≤ rate) (hrate' : rate ≤ 3/2)
    (k : ℕ) (hz : (2:ℝ)^k*m ≤ z) : rate^k*m ≤ profit rate k z x := by
  induction k generalizing z with
  | zero => simpa only [fold,profit,mul_zero,add_zero,pow_zero,one_mul] using hx
  | succ k ih =>
    have hrpos : 0 ≤ rate := by linarith
    have hp : 0 ≤ z := (mul_nonneg (by positivity) hm).trans hz
    by_cases h : x ≤ z
    · have hi := ih (z:=z/2) (by rw [pow_succ] at hz; linarith only [hz])
      have hprofit : profit rate (k+1) z x=rate*profit rate k (z/2) x := by
        simp only [profit,fold,truncated,ite_eq_left h]; ring
      rw [hprofit,pow_succ]
      nlinarith only [mul_le_mul_of_nonneg_left hi hrpos]
    · have hbonus (j : ℕ) (b : ℝ) : 0 ≤ fold rate (fun a => truncated a x) j b := by
        induction j generalizing b with
        | zero => rfl
        | succ j ih =>
          dsimp only [fold]
          exact add_nonneg (by dsimp only [truncated]; split <;> linarith only [hm,hx])
            (mul_nonneg hrpos (ih _))
      apply le_trans _ (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hrate) (hbonus (k+1) z)))
      have hpow := pow_le_pow_left₀ hrpos (by linarith only [hrate'] : rate ≤ 2) (k+1)
      exact ((mul_le_mul_of_nonneg_right hpow hm).trans hz).trans (le_of_not_ge h)

end LongTails.Proofs.SeparableLogisticDyadicMass
