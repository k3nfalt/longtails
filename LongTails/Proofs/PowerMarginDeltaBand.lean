import LongTails.Proofs.PowerMarginLargeRegime
import LongTails.Proofs.PowerMarginBarrier

open Real Finset MeasureTheory OracleTemplate
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginTuning

open PowerMarginJet PowerMarginMasked PowerMarginTube PowerMarginSchedule

variable {p : Params} {D L T a : ℝ} {n d l : ℕ}
set_option exponentiation.threshold 1024

namespace Regime

variable (H : Regime p n a D L T)
include H

open PowerMarginContrast PowerMarginResponse

lemma delta_min (W : Window D L d n l) :
    D⁻¹^3 ≤ p.κ*(64*p.ε/√d)^p.β := by
  have hd := W.hp
  have hk := H.k
  have he := H.eps
  have hb := H.b
  have hx := H.ambient
  have hm : D⁻¹^2 ≤ p.κ*p.ε^p.β := by
    rw [←sq_le_sq₀ (by positivity) (by positivity),←pow_mul,inv_pow]
    exact (inv_le_comm₀ (by positivity) (by positivity)).mpr
      (by rw [←one_div]; exact H.base.trans H.fourth)
  have hh : (√d)^p.β ≤ D := by
    have ht : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
    exact (rpow_le_rpow_of_exponent_le ht H.high.le).trans
      ((rpow_one _).le.trans ((le_self_pow₀ ht (by decide : (2:ℕ) ≠ 0)).trans
        ((sq_sqrt (by positivity)).le.trans W.dim)))
  rw [div_rpow (by positivity) (by positivity),← mul_div_assoc,show (3:ℕ) = 2+1 by decide,pow_succ]
  rw [← div_eq_mul_inv]
  exact div_le_div₀ (by positivity) (hm.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow he.le
    (by linarith) hb.le) hk.le)) (by positivity) hh

lemma delta_max (W : Window D L d n l) :
    32*(p.κ*(64*p.ε/√d)^p.β) ≤ 1 := by
  have hd := W.hp
  have hk := H.k
  have he := H.eps
  have hb := H.b
  have ha := H.pos
  have hm := (div_le_iff₀ ha).mp H.narrow
  have ht : 1 ≤ √d := Real.one_le_sqrt.mpr (by exact_mod_cast hd)
  have hh : 64*p.ε/√d ≤ a*(1/1024) :=
    (div_le_self (by positivity) ht).trans (by linarith)
  have hh' : (1/1024:ℝ)^p.β ≤ 1/32 := by
    refine (rpow_le_rpow_of_exponent_ge_of_imp (by norm_num) (by norm_num) H.low
      (by norm_num)).trans ?_
    rw [←sqrt_eq_rpow,sqrt_le_iff]
    norm_num
  have hu := mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hh hb.le) hk.le
  rw [mul_rpow ha.le (by norm_num),←mul_assoc] at hu
  linarith only [hu,mul_le_mul H.amplify hh' (by positivity) (by norm_num)]

lemma height : p.κ*(2^32*(a/2^34))^p.β ≤ 1/4 := by
  have ha := H.pos
  have hh : (1/4:ℝ)^p.β ≤ 1/2 := by
    refine (rpow_le_rpow_of_exponent_ge_of_imp (by norm_num) (by norm_num) H.low
      (by norm_num)).trans ?_
    rw [←sqrt_eq_rpow,sqrt_le_iff]
    norm_num
  rw [show 2^32*(a/2^34) = a*(1/4) by ring,mul_rpow ha.le (by norm_num),←mul_assoc]
  linarith only [mul_le_mul H.amplify hh (by positivity) (by norm_num)]

end Regime

end LongTails.Proofs.PowerMarginTuning
