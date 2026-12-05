import LongTails.Proofs.SeparableLogisticPairParameters

open LongTails.Proofs.SeparableLogisticPairFrame
open LongTails.Proofs.SeparableLogisticPairParameters
open LongTails.Proofs.SeparableLogisticPairScale

namespace LongTails.Proofs.SeparableLogisticPolynomialShadowScale

lemma budget {g B : ℝ} (hg : 0 < g) (hg' : g ≤ 1/2^128) (hB : 1 ≤ B*g^11)
    (t : ℕ) (ht : ((t : ℝ)+1)*g^8 ≤ 1) :
    B*(t*(2*Real.exp (-(B*g^2/4)))*(1+10*B)^t) ≤ cut g/4 := by
  obtain ⟨hb,_,_,_,hk⟩ := controls hg hg' hB
  have hbp := hk.scale
  have hd := hk.threshold
  have hg₁ : g ≤ 1 := by linarith
  have hlog := log_bound hg hg' hB
  have hl₀ := Real.log_nonneg (show 1 ≤ B by linarith)
  have hbig : 2^32*((t:ℝ)+1)*(1+Real.log B) ≤ B*g^2 := by
    have h₁ := mul_le_mul_of_nonneg_left hlog (by positivity : 0 ≤ (t:ℝ)+1)
    have h₂ := mul_le_mul_of_nonneg_right ht (mul_nonneg hbp.le (sq_nonneg g))
    nlinarith only [h₁,h₂]
  have hcut : 2/cut g ≤ B := by
    rw [div_le_iff₀ hd]
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hg.le hg₁ (show 8 ≤ 10 by decide)) hbp.le
    unfold cut; nlinarith
  have h₁ : 8*B/cut g ≤ 4*B^2 := by
    calc
      _ = 4*B*(2/cut g) := by ring
      _ ≤ 4*B*B := mul_le_mul_of_nonneg_left hcut (by positivity)
      _ = _ := by ring
  have h₂ : Real.log (1+10*B) ≤ 10+Real.log B := by
    have hh := Real.log_le_log (by positivity : 0 < 1+10*B) (show 1+10*B ≤ 11*B by linarith)
    rw [Real.log_mul (by norm_num) hbp.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<11)]
  have hl := Real.log_le_log (show 0 < 8*B/cut g by positivity) h₁
  rw [Real.log_mul (by norm_num) (pow_ne_zero _ hbp.ne'),Real.log_pow] at hl
  push_cast at hl
  let V := (8*B/cut g)*((t:ℝ)+1)*(1+10*B)^t
  have hV : 0 < V := by dsimp [V]; positivity
  have hV' : Real.log V ≤ B*g^2/4 := by
    dsimp only [V]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have h₃ := Real.log_le_sub_one_of_pos (show 0 < (t:ℝ)+1 by positivity)
    have h₄ := mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg t : 0 ≤ (t:ℝ))
    nlinarith only [hl,h₃,h₄,hbig,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4),
      hl₀,Nat.cast_nonneg t (α := ℝ),mul_nonneg (Nat.cast_nonneg t : 0 ≤ (t:ℝ)) hl₀]
  have hlim := Real.exp_le_exp.mpr hV'
  rw [Real.exp_log hV] at hlim
  have hh : V*Real.exp (-(B*g^2/4)) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]; exact hlim
  have hmul := mul_le_mul_of_nonneg_right hh hd.le
  dsimp only [V] at hmul
  have he : (8*B/cut g)*((t:ℝ)+1)*(1+10*B)^t*Real.exp (-(B*g^2/4))*cut g =
      8*B*((t:ℝ)+1)*(1+10*B)^t*Real.exp (-(B*g^2/4)) := by field_simp
  rw [he,one_mul] at hmul
  have hpos : 0 ≤ B*(1+10*B)^t*Real.exp (-(B*g^2/4)) := by positivity
  nlinarith only [hmul,hpos]

end LongTails.Proofs.SeparableLogisticPolynomialShadowScale
