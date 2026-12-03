import LongTails.Proofs.SeparableLogisticPairDepth
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace LongTails.Proofs.SeparableLogisticPairScale

lemma log_bound {g B : ℝ} (hg : 0 < g) (hg' : g ≤ (1/2^128 : ℝ)) (hB : 1 ≤ B*g^11) :
    2^32*(1+Real.log B) ≤ B*g^10 := by
  have hbp : 0 < B := by
    by_contra! hb; linarith [mul_nonpos_of_nonpos_of_nonneg hb (pow_nonneg hg.le 11)]
  let x := Real.sqrt g
  have hxp : 0 < x := Real.sqrt_pos.mpr hg
  have hxsq : x^2=g := Real.sq_sqrt hg.le
  have hx : x ≤ (1/2^64 : ℝ) := by
    have hc : (1/2^64 : ℝ)^2=1/2^128 := by norm_num
    nlinarith [hxsq,hg',hc]
  have hl : g*(-Real.log g) ≤ 2*x := by
    have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr hxp)
    rw [Real.log_inv] at h₁
    have hr := Real.log_pow x 2
    rw [hxsq] at hr
    have he : g*x⁻¹=x := by rw [← hxsq,pow_two]; field_simp
    have hm := mul_le_mul_of_nonneg_left h₁ hg.le
    have hmul := congrArg (fun z : ℝ => z*g) hr
    push_cast at hmul
    nlinarith only [hm,hmul,he,hg.le]
  let Y := B*g^11
  have hY : 1 ≤ Y := hB
  have hlog : Real.log B = Real.log Y-11*Real.log g := by
    dsimp only [Y]; rw [Real.log_mul hbp.ne' (pow_ne_zero _ hg.ne'),Real.log_pow]
    push_cast; ring
  have hlogY := Real.log_le_sub_one_of_pos (show 0 < Y by linarith)
  have hYg := mul_le_mul_of_nonneg_right hlogY hg.le
  have hga : 2^32*g ≤ 1/2 := by linarith
  have hxa : 2^32*(22*x) ≤ 1/2 := by linarith
  have hmul := mul_le_mul_of_nonneg_right hga (show 0 ≤ Y by linarith)
  apply (le_of_mul_le_mul_right _ hg)
  have he : B*g^10*g=Y := by dsimp only [Y]; ring
  rw [he,hlog]
  nlinarith only [hYg,hl,hmul,hxa,hY]

lemma geometry {g : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^128) :
    0 ≤ 1-38*g^2 ∧ 1-38*g^2 ≤ 1 ∧ (3/4 : ℝ) ≤ (1-38*g^2)^⌊1/(256*g^2)⌋₊ := by
  have hsq := pow_le_pow_left₀ hg.le hg' 2
  have hx : 0 ≤ 1-38*g^2 := by linarith
  have hJ := Nat.floor_le (show 0 ≤ 1/(256*g^2) by positivity)
  let J := ⌊1/(256*g^2)⌋₊
  have hcost : (J : ℝ)*(256*g^2) ≤ 1 := (le_div_iff₀ (by positivity)).mp hJ
  refine ⟨hx,by linarith [sq_nonneg g],?_⟩
  have hh := one_add_mul_le_pow (show -2 ≤ -(38*g^2) by linarith) J
  change 3/4 ≤ (1-38*g^2)^J
  rw [← sub_eq_add_neg] at hh
  nlinarith

end LongTails.Proofs.SeparableLogisticPairScale
