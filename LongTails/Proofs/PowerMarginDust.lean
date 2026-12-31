import LongTails.Proofs.PowerMarginSchedule

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

lemma gamma : 4*(1/2:ℝ)^l ≤ 1 := by
  rw [one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
  exact le_trans (by linarith only [W.hd] : 4 ≤ D) W.top

lemma tiny {δ β : ℝ} (hu : δ ≤ 1) (hb : 1/2 ≤ β) :
    δ*(4*(1/2:ℝ)^l)^β*n ≤ 1/128 := by
  have hx := W.pos
  have hg : (4*(1/2:ℝ)^l)^β ≤ 2/D^8 := by
    refine (rpow_le_rpow_of_exponent_ge_of_imp (by positivity) W.gamma hb
      (by intro h; exact False.elim ((ne_of_gt (by positivity)) h))).trans ?_
    rw [←sqrt_eq_rpow,sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    rw [one_div,inv_pow,div_pow,←pow_mul,←div_eq_mul_inv]
    gcongr
    · norm_num
    · exact W.power
  calc
    _ ≤ 1*(2/D^8)*D^2 := by have := W.length; gcongr
    _ ≤ _ := by
      field_simp
      nlinarith only [W.hd,le_self_pow₀ W.large (by decide : (6:ℕ) ≠ 0)]

lemma dust (ht : D⁻¹^4 ≤ τ) :
    (4*l+2:ℝ)*(2*n+1:ℝ)^2*(4/5:ℝ)^(8*l) ≤ τ*(1/2:ℝ)^l := by
  have hx := W.pos
  have he : (4*l+2:ℝ)*(2*n+1:ℝ)^2 ≤ D^12 := by
    have h₁ : 4*(l:ℝ)+2 ≤ D^2 := by nlinarith only [W.finish,W.log_le,W.hd]
    have h₂ : 2*(n:ℝ)+1 ≤ D^3 := by
      nlinarith only [W.length,W.hd,mul_le_mul_of_nonneg_right
        (show 3 ≤ D by linarith only [W.hd]) (sq_nonneg D)]
    exact (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h₂ 2) (sq_nonneg _)
      (by positivity)).trans (by
        rw [←pow_mul,←pow_add]; exact pow_le_pow_right₀ W.large (by decide))
  refine (mul_le_mul he weight (by positivity) (by positivity)).trans ?_
  simp only [one_div,inv_pow]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ht (by positivity))
  field_simp
  convert W.power using 1

lemma mesh {R : ℝ} (ht : D⁻¹^4 ≤ τ) (hr : 1 ≤ R) :
    2*(1024*τ*(4*(1/2:ℝ)^l)+(4*l+2)*(2*n+1:ℝ)^2*(4/5:ℝ)^(8*l)) ≤
      12*(1024*τ)*R*√(4*(1/2:ℝ)^l) := by
  have hx := W.pos
  have ht' : 0 < τ := lt_of_lt_of_le (by positivity) ht
  have hs : (1/2:ℝ)^l ≤ √(4*(1/2:ℝ)^l) := by
    apply le_sqrt_of_sq_le
    have hh : (1/2:ℝ)^l ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [show 0 ≤ (1/2:ℝ)^l by positivity]
  refine le_trans ?_ (mul_le_mul
    (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 12*(1024*τ)) hr)
    hs (by positivity) (by positivity))
  linarith only [W.dust ht,show 0 ≤ τ*(1/2:ℝ)^l by positivity]

end Window

end LongTails.Proofs.PowerMarginSchedule
