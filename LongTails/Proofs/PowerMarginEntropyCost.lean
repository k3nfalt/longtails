import LongTails.Proofs.PowerMarginScarce

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

omit W in
lemma entropy_eq (d l : ℕ) :
    entropy (Space d) (8*l) = (d+d)*(4*(8*l+1)+1) := by
  simp [entropy,Space,Module.finrank_prod]

lemma tail :
    2*(9/10:ℝ)^d + 2*((l:ℝ)+1)*(6*exp (-(entropy (Space d) (8*l):ℝ))) ≤ 1/2^20 := by
  have hd := W.many
  have hl : 2*((l:ℝ)+1)*6 ≤ 4096*d := by linarith only [W.finish,W.log_le,W.hlo,hd]
  have hp : 0 < (d:ℝ) := by linarith only [hd]
  have he : (9/10:ℝ)^d ≤ 10/d := by
    rw [le_div_iff₀ (by linarith)]
    have hh := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/9) d
    rw [show 1+(1:ℝ)/9 = (9/10)⁻¹ by norm_num,inv_pow] at hh
    have hu : (d:ℝ)/10 ≤ ((9/10:ℝ)^d)⁻¹ := by linarith [Nat.cast_nonneg (α:=ℝ) d]
    rw [le_inv_comm₀ (by positivity) (by positivity),inv_div] at hu
    exact (le_div_iff₀ (by positivity)).mp hu
  have hg : exp (-(entropy (Space d) (8*l):ℝ)) ≤ ((d:ℝ)^2)⁻¹ := by
    rw [exp_neg]
    apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
    have hm : 2*(d:ℝ) ≤ entropy (Space d) (8*l) := by
      rw [entropy_eq]
      exact_mod_cast (by nlinarith : 2*d ≤ (d+d)*(4*(8*l+1)+1))
    rw [two_mul] at hm
    exact le_trans (by rw [exp_add, sq]; gcongr <;> linarith [add_one_le_exp (d:ℝ)])
      (exp_le_exp.mpr hm)
  rw [←mul_assoc (2*((l:ℝ)+1))]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul hl hg (exp_pos _).le (by positivity))).trans ?_
  field_simp
  nlinarith only [hd,hp,mul_le_mul_of_nonneg_right hd hp.le]

lemma root : √(entropy (Space d) (8*l)) ≤ 128*√d*√L := by
  have hL := W.size
  have hn : 0 ≤ L := by linarith
  rw [entropy_eq,sqrt_le_iff]
  push_cast
  simp only [mul_pow,sq_sqrt hn,sq_sqrt (Nat.cast_nonneg (α:=ℝ) d)]
  have hc := Nat.cast_nonneg (α:=ℝ) d
  exact ⟨by positivity,by nlinarith only [mul_le_mul_of_nonneg_left W.finish hc,
    mul_le_mul_of_nonneg_left hL hc,hc]⟩

end Window

end LongTails.Proofs.PowerMarginSchedule
