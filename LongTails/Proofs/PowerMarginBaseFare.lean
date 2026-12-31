import LongTails.Proofs.PowerMarginVelocity

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

set_option maxRecDepth 3000 in
lemma basic {R δ : ℝ} (hr : 0 < R) (hd : 0 < δ) :
    √(n*(72*(R+(l+1:ℝ)*(80*R))^2*(δ^2*(5+32*l)))) ≤
      2^30*L^2*√n*δ*R := by
  have hL := zero_lt_one.trans_le W.size
  have hu : R+(l+1:ℝ)*(80*R) ≤ 2^14*L*R := by
    nlinarith only [mul_le_mul_of_nonneg_right W.finish hr.le,
      mul_le_mul_of_nonneg_right W.size hr.le,hr]
  have hh : 5+32*(l:ℝ) ≤ 2^12*L^2 := by nlinarith only [W.size,W.finish]
  refine sqrt_le_iff.mpr ⟨by positivity,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
      (by norm_num : (0:ℝ) ≤ 72)) (mul_le_mul_of_nonneg_left hh (sq_nonneg δ))
    (by positivity) (by positivity)) (Nat.cast_nonneg (α:=ℝ) n)) ?_
  simp only [mul_pow,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n)]
  ring_nf
  gcongr
  norm_num

set_option exponentiation.threshold 1024 in
lemma short {δ : ℝ} (hd : 0 < δ) (hτ : 0 < τ)
    (h : n*δ^2*τ^2 ≤ D/(2^606*C^4*L^29)) :
    2^250*C^2*L^14*√L*√n*δ*τ ≤ √d/64 := by
  have hL := zero_lt_one.trans_le W.size
  have hc := zero_lt_one.trans_le Cpos
  rw [←sq_le_sq₀ (by positivity) (by positivity)]
  simp only [mul_pow,div_pow,sq_sqrt (Nat.cast_nonneg (α:=ℝ) n),
    sq_sqrt (Nat.cast_nonneg (α:=ℝ) d),sq_sqrt hL.le]
  rw [le_div_iff₀ (by positivity)] at h ⊢
  ring_nf at h ⊢
  linarith only [h,W.hlo,Nat.cast_nonneg (α:=ℝ) d]

end Window

end LongTails.Proofs.PowerMarginSchedule
