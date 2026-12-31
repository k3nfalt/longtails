import LongTails.Proofs.PowerMarginTwins

open Real Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginTariffs

open PowerMarginLimits PowerMarginResponse PowerMarginForest PowerMarginBand PowerMarginAxle

variable {L K B h D : ℝ} {l n : ℕ}

variable {E : Type}
  (F : Forest n E) {x : ℝ}

lemma steep_le (hx : 32 ≤ x) (hn : (n:ℝ) ≤ x) (hγ : F.m.γ ≤ 1)
    (hg : F.m.γ⁻¹ ≤ x) (hδ : F.m.δ ≤ 1) : steep F ≤ x^6 := by
  have hh := F.m.hγ
  have hd := F.m.hδ
  have hx' : 1 ≤ x := by linarith
  have he : (F.m.γ^2)^(-F.m.a) ≤ x^2 := by
    rw [rpow_neg (by positivity),← inv_rpow (by positivity),← inv_pow]
    have ht : 1 ≤ F.m.γ⁻¹ := one_le_inv₀ hh |>.mpr hγ
    exact (rpow_le_self_of_one_le (one_le_pow₀ ht)
      (by linarith [F.m.ha'] : F.m.a ≤ 1)).trans (pow_le_pow_left₀ (by positivity) hg 2)
  calc
    _ ≤ x*(x*(x*x^2)*x) := by unfold steep; gcongr <;> linarith
    _ = _ := by ring

lemma light_le (hx : 32 ≤ x) (hn : (n:ℝ) ≤ x) (hs : steep F ≤ x^6)
    (hb : 0 ≤ B) (hb' : B ≤ x) : lightCost F B ≤ x^34 := by
  have hx' : 1 ≤ x := by linarith
  have h₀ : 0 < x := by linarith
  have h₁ : 0 ≤ steep F := by
    have := F.m.hγ
    have := F.m.hδ
    unfold steep
    positivity
  have hl : (16:ℝ)*(n+1) ≤ x^2 := by nlinarith
  have hm : (4:ℝ)*n ≤ x^2 := by nlinarith
  calc
    _ ≤ 8*(x^4*(x^2)^2*(x^2)^4+(x*(x*x^6))^4) := by unfold lightCost; gcongr
    _ = 8*(x^16+x^32) := by ring
    _ ≤ 8*(x^32+x^32) := by gcongr; norm_num
    _ = 16*x^32 := by ring
    _ ≤ x^2*x^32 := by gcongr; nlinarith
    _ = _ := by ring

lemma power_le {A G : ℝ} (hx : 32 ≤ x) (hn : (n:ℝ) ≤ x) (ha : 0 < A)
    (ha' : A⁻¹ ≤ x) (hg : G ≤ x^34) : power n A G ≤ x^40 := by
  have hx' : 1 ≤ x := by linarith
  have h₀ : 0 < x := by linarith
  have he : 2*(1+(n:ℝ)) ≤ x^34 := le_trans (by nlinarith : 2*(1+(n:ℝ)) ≤ x^2)
    (pow_le_pow_right₀ hx' (by norm_num))
  have ht : G+2*(1+n) ≤ x^35 := by
    rw [show (35:ℕ)=34+1 by decide,pow_succ]
    nlinarith only [hg,he,mul_le_mul_of_nonneg_left (show 2 ≤ x by linarith) (pow_nonneg h₀.le 34)]
  rw [power,div_eq_mul_inv,←inv_pow]
  calc
    _ ≤ 1 + x*x^35*x^2 := by
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)))
        (sq_nonneg _)).trans (by gcongr)
    _ = 1+x^38 := by ring
    _ ≤ x^38+x^38 := by gcongr; exact one_le_pow₀ hx'
    _ ≤ x^38*x^2 := by rw [←mul_two]; gcongr; nlinarith
    _ = _ := by ring

end LongTails.Proofs.PowerMarginTariffs
