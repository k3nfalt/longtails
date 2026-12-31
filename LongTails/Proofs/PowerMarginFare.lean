import LongTails.Proofs.PowerMarginBoundCost
import LongTails.Proofs.PowerMarginDust

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

open PowerMarginTariffs PowerMarginResponse PowerMarginBand PowerMarginForest
  PowerMarginLimits

lemma huge : ((2:ℝ)^l)^4 ≤ exp (512*L) := by
  refine (pow_le_pow_left₀ (by positivity) W.small 4).trans ?_
  rw [←exp_nat_mul,exp_le_exp]
  push_cast
  linarith only [W.size]

lemma fare {E : Type} (F : Forest n E) (hγ : F.m.γ = 4*(1/2:ℝ)^l)
    (hδ : F.m.δ ≤ 1) (hd : D⁻¹^3 ≤ F.m.δ) (j : Fin (l+1)) :
    Bounds F (band l j) L l := by
  have hh : 1 ≤ (2:ℝ)^l := one_le_pow₀ (by norm_num)
  have hp := W.pos
  refine ⟨W.size,W.finish,band_pos l j,hγ.symm ▸ W.gamma,hδ,?_,?_,?_⟩
  · exact le_trans (by exact_mod_cast W.span : (n:ℝ) ≤ 2^l)
      ((le_self_pow₀ hh (by decide : (4:ℕ) ≠ 0)).trans W.huge)
  · refine le_trans ?_ ((le_self_pow₀ hh (by decide : (4:ℕ) ≠ 0)).trans W.huge)
    rw [hγ,one_div,inv_pow,mul_inv,inv_inv]
    exact mul_le_of_le_one_left (by positivity) (by norm_num)
  · have ht := band_pos l j
    have hx := F.m.hδ
    refine le_trans ?_ W.huge
    rw [price,inv_le_comm₀ (by positivity) (by positivity),←inv_pow,←one_div,
      show (4:ℕ) = 3+1 from rfl,pow_succ]
    have hm : 1/(2:ℝ)^l ≤ D⁻¹ := by
      rw [one_div]; exact (inv_le_inv₀ (by positivity) hp).mpr W.top
    have hu := band_min l j
    rw [one_div_pow] at hu
    exact mul_le_mul ((pow_le_pow_left₀ (by positivity) hm 3).trans
      (hd.trans (le_mul_of_one_le_left hx.le (by norm_num)))) hu (by positivity) (by positivity)

end Window

end LongTails.Proofs.PowerMarginSchedule
