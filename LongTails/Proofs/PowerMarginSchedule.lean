import LongTails.Proofs.PowerMarginStair

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

structure Window (D L : ℝ) (d n l : ℕ) : Prop where
  hd : 2^80 ≤ D
  hlo : D ≤ 3*d
  hhi : 2*(d:ℝ) ≤ D
  hl : L = log (8*D)
  start : 32*L ≤ l
  finish : (l:ℝ) ≤ 64*L
  hc : C ≤ D
  hn : (n:ℝ) ≤ D^2/2^30

namespace Window

variable (W : Window D L d n l)
include W

lemma large : 1 ≤ D := by linarith only [W.hd]

lemma pos : 0 < D := zero_lt_one.trans_le W.large

lemma size : 1 ≤ L := by
  have hd := W.large
  rw [W.hl,le_log_iff_exp_le (by linarith)]
  linarith only [exp_one_lt_d9,hd]

lemma log_le : L ≤ D := by
  have hd := W.pos
  have hb : 8*D ≤ exp D := by
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ D/2+1) (add_one_le_exp (D/2)) 2
    rw [sq,sq,←exp_add,add_halves] at hh
    nlinarith [W.hd]
  rw [W.hl,log_le_iff_le_exp (by positivity)]
  exact hb

lemma hp : 0 < d := by
  exact_mod_cast (show (0:ℝ) < d by linarith only [W.hlo,W.pos])

lemma length : (n:ℝ) ≤ D^2 := W.hn.trans (div_le_self (sq_nonneg _) (by norm_num))

lemma dim : (d:ℝ) ≤ D := by linarith only [W.hhi,Nat.cast_nonneg (α:=ℝ) d]

lemma power : D^16 ≤ (2:ℝ)^l := by
  have hd := W.pos
  have he : log D ≤ L := by rw [W.hl]; exact log_le_log hd (by linarith)
  rw [← log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith only [he,W.start,mul_le_mul_of_nonneg_left
    (show (1/2:ℝ) ≤ log 2 by linarith [log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) l)]

lemma top : D ≤ (2:ℝ)^l := (le_self_pow₀ W.large (by norm_num : (16:ℕ) ≠ 0)).trans W.power

lemma span : n ≤ 2^l := by
  have he := W.length.trans ((pow_le_pow_right₀ W.large (by norm_num : (2:ℕ) ≤ 16)).trans W.power)
  exact_mod_cast he

lemma small : (2:ℝ)^l ≤ exp (64*L) := by
  rw [←log_le_log_iff (by positivity) (by positivity),log_exp,Real.log_pow]
  exact (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])).trans W.finish

omit W in
lemma weight : (4/5:ℝ)^(8*l) ≤ ((2:ℝ)^l)⁻¹^2 := by
  rw [pow_mul,show ((2:ℝ)^l)⁻¹^2 = ((2:ℝ)⁻¹^2)^l by rw [←inv_pow,←pow_mul,←pow_mul,mul_comm l]]
  exact pow_le_pow_left₀ (by positivity) (by norm_num) _

end Window

end LongTails.Proofs.PowerMarginSchedule
