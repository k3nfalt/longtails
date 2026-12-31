import LongTails.Proofs.PowerMarginRegime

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

lemma delta_cost (W : Window D L d n l) :
    T*(p.κ*(64*p.ε/√d)^p.β)^2 ≤ 2^14*D := by
  have hd := W.hp
  have hk := H.k
  have he := H.eps
  have hb := H.b
  have hx := H.ambient
  have hs : (D/(d:ℝ))^p.β ≤ 3 := by
    refine (rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).mpr W.hlo) hb.le).trans ?_
    exact (rpow_le_rpow_of_exponent_le (by norm_num) H.high.le).trans_eq (rpow_one _)
  have hu : (64:ℝ)^p.β ≤ 64 :=
    (rpow_le_rpow_of_exponent_le (by norm_num) H.high.le).trans_eq (rpow_one _)
  calc
    _ = D*((64:ℝ)^p.β)^2*(D/(d:ℝ))^p.β := by
      rw [H.ht,rpow_add hx,rpow_one,div_rpow (by positivity) (by positivity),
        mul_rpow (by positivity) (by positivity),div_rpow hx.le (by positivity)]
      have hh : ((√d)^p.β)^2 = (d:ℝ)^p.β := by
        rw [← rpow_mul_natCast (by positivity),mul_comm p.β,rpow_natCast_mul (by positivity),
          sq_sqrt (by positivity)]
      simp only [mul_pow,div_pow,hh]
      field_simp
    _ ≤ D*64^2*3 := by gcongr
    _ ≤ _ := by linarith

lemma cheap (W : Window D L d n l) :
    n*(p.κ*(64*p.ε/√d)^p.β)^2*(2^40*p.ε/a)^2 ≤ D/(2^606*C^4*L^29) := by
  have hc := zero_lt_one.trans_le Cpos
  have hl := zero_lt_one.trans_le H.log
  have ht := H.cost
  have hd := H.ambient
  have he := H.eps
  have ha := H.pos
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right H.hmax
    (sq_nonneg _)) (sq_nonneg _)) ?_
  have hh := H.delta_cost W
  field_simp
  rw [mul_comm (64:ℝ),mul_pow p.κ] at hh
  rwa [mul_assoc]

end Regime

end LongTails.Proofs.PowerMarginTuning
