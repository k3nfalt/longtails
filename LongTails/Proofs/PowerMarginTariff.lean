import LongTails.Proofs.PowerMarginPrice

namespace LongTails.Proofs.PowerMarginTariff

open Finset Real
open LongTails.Setups.PowerMarginConvex
open PowerMarginLabels

variable {k M : ℕ} {L D β : ℝ}

lemma scale (hd : 1 ≤ D) (hb : 0 < β) (hu : β ≤ 1) (hL : L = log (8*D)/β) :
    1 ≤ log (8*D) ∧ log (8*D) ≤ L := by
  have h : 1 ≤ log (8*D) := (le_log_iff_exp_le (by linarith)).mpr (by linarith [exp_one_lt_d9])
  exact ⟨h,hL ▸ (le_div_iff₀ hb).mpr (by nlinarith)⟩

lemma plan (hk : 1 ≤ (k:ℝ)) (hkd : k ≤ D) (hb : 0 < β) (hu : β ≤ 1)
    (hL : L = log (8*D)/β) (hM : M = ⌈exp (8*L)⌉₊) :
    8*log (↑(((2*M+1)*k)^2:ℕ):ℝ) - 4*log (1/(8*D)^4) ≤ D*(32*√(L/D))^2 := by
  have hd : 1 ≤ D := hk.trans hkd
  have hd' : 0 < D := by linarith
  obtain ⟨hl,hl'⟩ := scale hd hb hu hL
  have h₁ : 8*D ≤ exp L := (log_le_iff_le_exp (by positivity)).mp hl'
  have h₂ : (M:ℝ) < exp (8*L)+1 := hM ▸ Nat.ceil_lt_add_one (exp_pos _).le
  have h₃ : 1 ≤ (M:ℝ) := by
    rw [hM]
    exact le_trans (by rw [Real.one_le_exp_iff]; linarith) (Nat.le_ceil _)
  have h₄ : (2*M+1:ℝ) ≤ exp (9*L) := by
    have he := mul_le_mul_of_nonneg_right (show 5 ≤ exp L by linarith) (exp_pos (8*L)).le
    rw [← exp_add,show L+8*L = 9*L by ring] at he
    have hh : 1 ≤ exp (8*L) := one_le_exp_iff.mpr (by linarith)
    linarith
  have h₅ : log (((2*M+1:ℝ)*k)^2) ≤ 20*L := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    rw [show 20*L = (2:ℕ)*(9*L+L) by push_cast; ring,Real.exp_nat_mul,exp_add]
    exact pow_le_pow_left₀ (by positivity) (mul_le_mul h₄ (by linarith) (by positivity)
      (exp_pos _).le) 2
  push_cast
  rw [log_div one_ne_zero (by positivity),log_one,log_pow (8*D) 4,mul_pow 32,
    sq_sqrt (div_nonneg (by linarith) hd'.le)]
  push_cast
  linarith only [h₅,hl',hl,mul_div_cancel₀ L hd'.ne']

lemma tariff {p : Params} {a : ℝ} (hp : parameterRange p) (hu : p.β ≤ 1)
    (ha : 0 < a) (hk : 1 ≤ (k:ℝ)) (hkd : k ≤ (p.d:ℝ))
    (hL : L = log (8*p.d)/p.β) (hM : M = ⌈exp (8*L)⌉₊) :
    fee p k M a (8*(p.d:ℝ)^3) (32*√(L/p.d)) (1/(8*p.d)^4) ≤
      2^18 * p.κ*a^p.β* L*(L/p.d)^(p.β/2) := by
  let d := (p.d:ℝ)
  have hb := hp.2.1.1
  have hκ := hp.2.2.1
  have hd : 1 ≤ d := hk.trans hkd
  have hd' : 0 < d := by linarith
  obtain ⟨hl,hl'⟩ := scale hd hb hu hL
  have hL' : 1 ≤ L := hl.trans hl'
  have hp' : 0 < L := by linarith
  have hδ : 0 < (L/d)^(p.β/2) := by positivity
  have hlo : 1/d ≤ L*(L/d)^(p.β/2) := by
    calc
      _ ≤ (1/d)^(p.β/2) := by
        simpa using rpow_le_rpow_of_exponent_ge (by positivity : 0 < 1/d)
          (one_div_le_one_div_of_le (by norm_num) hd |>.trans (by norm_num : (1:ℝ)/1 ≤ 1)) (by linarith : p.β/2 ≤ 1)
      _ ≤ (L/d)^(p.β/2) := rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_right hL' hd'.le) (by positivity)
      _ ≤ _ := le_mul_of_one_le_left hδ.le hL'
  have hj := plan hk hkd hb hu hL hM
  rw [log_div one_ne_zero (by positivity),log_one,log_pow (8*p.d) 4,mul_pow 32,
    sq_sqrt (by positivity : 0 ≤ L/(p.d:ℝ))] at hj
  have hlog : log (↑(((2*M+1)*k)^2:ℕ):ℝ) ≤ 128*L := by
    have he : (p.d:ℝ)*(L/p.d) = L := mul_div_cancel₀ L (by positivity)
    change 1 ≤ log (8*p.d) at hl
    norm_num only [Nat.cast_ofNat] at hj
    linarith only [hj,hl,he]
  have he : (1/(M:ℝ))^p.β ≤ 1/(8*d)^8 := by
    have hm : exp (8*L) ≤ M := hM ▸ Nat.le_ceil _
    apply (rpow_le_rpow (by positivity) (one_div_le_one_div_of_le (exp_pos _) hm) hb.le).trans_eq
    rw [one_div,inv_rpow (exp_pos _).le,← Real.exp_mul,hL]
    rw [show 8*(log (8*p.d)/p.β)*p.β = (8:ℕ)*log (8*d) by
      unfold d; push_cast; field_simp,Real.exp_nat_mul,exp_log (by positivity),one_div]
  have h₀ : (1/(M:ℝ))^p.β*(8*d^3) ≤ L*(L/d)^(p.β/2) := by
    apply (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 8*d^3)).trans
    apply le_trans _ hlo
    field_simp
    nlinarith [one_le_pow₀ hd (n:=4)]
  have h₁ : 4*(↑(k*4:ℕ)*(1/(8*d)^4)) ≤ L*(L/d)^(p.β/2) := by
    apply le_trans _ hlo
    push_cast
    field_simp
    change (k:ℝ) ≤ d at hkd
    linarith only [hkd,hd,show d ≤ d^3 by simpa using pow_le_pow_right₀ hd (show 1 ≤ 3 by norm_num)]
  have h₂ : (2*(32*√(L/d)))^p.β ≤ 64*(L/d)^(p.β/2) := by
    rw [← mul_assoc,show (2:ℝ)*32=64 by norm_num,Real.mul_rpow (by norm_num) (by positivity),
      sqrt_eq_rpow,← rpow_mul (by positivity),show 1/2*p.β = p.β/2 by ring]
    apply mul_le_mul_of_nonneg_right _ hδ.le
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 64) hu
  have h₃ : (2*a)^p.β ≤ 2*a^p.β := by
    rw [Real.mul_rpow (by norm_num) ha.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu
  unfold fee
  apply le_trans (b := p.κ*(2*a)^p.β*(131072*L*(L/d)^(p.β/2)))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    change 8*(2*(32*√(L/d)))^p.β * _ + (1/(M:ℝ))^p.β*(8*d^3) +
      4*(↑(k*4:ℕ)*(1/(8*d)^4)) ≤ _
    linarith only [h₀,h₁,mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ (2*(32*√(L/d)))^p.β by positivity),mul_le_mul_of_nonneg_right h₂ hp'.le,
      mul_nonneg hp'.le hδ.le]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ hκ.le) (by positivity)).trans_eq
    (by unfold d; ring)

end LongTails.Proofs.PowerMarginTariff
