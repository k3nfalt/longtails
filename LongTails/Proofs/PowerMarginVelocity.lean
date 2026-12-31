import LongTails.Proofs.PowerMarginSchedule

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

noncomputable def radius (L : ℝ) := 2^100*C^2*L^5*√L

lemma radius_one : 1 ≤ radius L :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ Cpos))
    (one_le_pow₀ W.size)) (Real.one_le_sqrt.mpr W.size)

lemma mn : 1 ≤ 8*l := by
  have h : (1:ℝ) ≤ l := by linarith only [W.size,W.start]
  have : 1 ≤ l := by exact_mod_cast h
  omega

lemma velocity {h : ℝ} (hh : 0 < h) :
    2*speed (8*l) h ≤ 2^32*C*L^2/h := by
  have hc := zero_lt_one.trans_le Cpos
  have ha : (8:ℝ)*l ≤ 512*L := by linarith only [W.finish]
  have hb : (8:ℝ)*l+1 ≤ 513*L := by linarith only [ha,W.size]
  have he := mul_le_mul ha hb (by positivity) (by linarith)
  unfold speed rate
  push_cast
  field_simp
  nlinarith only [he,sq_nonneg L]

lemma reach (i : Fin (l+1)) :
    16*(2*speed (8*l) (band l i))^3 ≤ (2:ℝ)^(8*l) := by
  have hc := zero_lt_one.trans_le Cpos
  have hp := W.pos
  have hL := zero_lt_one.trans_le W.size
  have hh : 2^32*C*L^2 ≤ (2:ℝ)^l := by
    refine le_trans ?_ W.power
    calc
      _ ≤ D*D*D^2 := by
        have := W.hc
        have := W.log_le
        have : 2^32 ≤ D := by linarith only [W.hd]
        gcongr
      _ = D^4 := by ring
      _ ≤ _ := pow_le_pow_right₀ W.large (by norm_num)
  have hb : 2*speed (8*l) (band l i) ≤ ((2:ℝ)^l)^2 := by
    refine (W.velocity (band_pos l i)).trans ?_
    refine le_trans (b := (2:ℝ)^l / (1/2:ℝ)^l) (by have := band_min l i; gcongr) (le_of_eq ?_)
    rw [one_div,inv_pow,div_inv_eq_mul,sq]
  have hs : 16 ≤ ((2:ℝ)^l)^2 := by nlinarith only [W.hd,W.top]
  have := speed_nonneg (band_pos l i) (8*l)
  refine (mul_le_mul hs (pow_le_pow_left₀ (by positivity) hb 3) (by positivity)
    (by positivity)).trans_eq ?_
  rw [←pow_mul,←pow_mul,←pow_add]; congr 1; ring

end Window

end LongTails.Proofs.PowerMarginSchedule
