import LongTails.Proofs.PowerMarginSchedule

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

lemma many : (2:ℝ)^76 ≤ d := by linarith only [W.hlo,W.hd]

lemma rank_low : (d:ℝ)/2^17 ≤ (↑(d/2^16:ℕ) : ℝ) := by
  have hd : 2^76 ≤ d := by exact_mod_cast W.many
  have he : d ≤ (d/2^16)*2^17 := by norm_num at hd ⊢; omega
  rw [div_le_iff₀ (by norm_num)]
  exact_mod_cast he

omit W in
lemma rank_high : √(↑(d/2^16:ℕ) : ℝ) ≤ √d/256 := by
  have he : (d/2^16)*2^16 ≤ d := Nat.div_mul_le_self _ _
  have h : (↑(d/2^16:ℕ):ℝ)*2^16 ≤ d := by exact_mod_cast he
  rw [sqrt_le_iff,div_pow,sq_sqrt (by positivity)]
  exact ⟨by positivity,by linarith⟩

lemma width : 2*(n:ℝ)+1+1 ≤ exp ((d:ℝ)/8) := by
  have hd := W.many
  have he : 2*(n:ℝ)+1+1 ≤ 32*(d:ℝ)^2 := by
    have hh := pow_le_pow_left₀ W.pos.le W.hlo 2
    nlinarith only [W.length,hh,hd]
  have ht : 32*(d:ℝ)^2 ≤ ((d:ℝ)/32)^4 := by
    have h : (2:ℝ)^25 ≤ (d:ℝ)^2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (d:ℝ))]
  have hs : (d:ℝ)/32 ≤ exp ((d:ℝ)/32) := by linarith only [add_one_le_exp ((d:ℝ)/32)]
  refine (he.trans ht).trans ((pow_le_pow_left₀ (by positivity) hs 4).trans_eq ?_)
  rw [←exp_nat_mul]
  congr 1
  push_cast
  ring

lemma rare : (2:ℝ)^n*((2*n+1+1:ℝ)^2)^(d/2^16) * exp (-(d:ℝ)*(d/2^16:ℕ)/2) ≤ 1/64 := by
  let r := d/2^16
  have hh : (n:ℝ)+6 ≤ d*(r:ℝ)/4 := by
    have hl : (d:ℝ)/2^17 ≤ (r:ℝ) := W.rank_low
    nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) d),
      pow_le_pow_left₀ W.pos.le W.hlo 2,W.hn,W.many,
      pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2^76) W.many 2]
  calc
    _ ≤ exp 1^n*(exp ((d:ℝ)/8)^2)^r * exp (-(d:ℝ)*r/2) := by
      have := W.width
      have : (2:ℝ) ≤ exp 1 := by linarith [exp_one_gt_d9]
      change (2:ℝ)^n*((2*n+1+1:ℝ)^2)^r * exp (-(d:ℝ)*r/2) ≤ _
      gcongr
    _ ≤ exp (-6) := by
      rw [←exp_nat_mul,←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add,exp_le_exp]
      push_cast
      linarith only [hh]
    _ ≤ _ := by
      rw [exp_neg,one_div,inv_le_inv₀ (by positivity) (by positivity),
        show (6:ℝ) = (6:ℕ)*1 by norm_num,exp_nat_mul]
      exact le_trans (by norm_num : (64:ℝ) ≤ 2^6)
        (pow_le_pow_left₀ (by norm_num) (by linarith [exp_one_gt_d9]) _)

end Window

end LongTails.Proofs.PowerMarginSchedule
