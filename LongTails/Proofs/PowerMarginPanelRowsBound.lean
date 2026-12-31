import LongTails.Proofs.PowerMarginPanelSupply

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open LongTails.Setups.PowerMarginConvex PowerMarginLink PowerMarginMasked

variable {p : Params} {a : ℝ}

variable {n : ℕ} {M L D : ℝ}
set_option exponentiation.threshold 1400

namespace Beam

namespace Field

variable (F : Field p a M L D k n)

include F

lemma row_product : k*(2^660*L^82) ≤ M :=
  (le_div_iff₀ (by have := F.depth_pos; positivity)).mp F.count

lemma control :
    2^20*L*√k ≤ ((2^150*L^20)⁻¹)^2*√p.d := by
  have hl := F.depth_pos
  have hd := F.dim_pos
  rw [←F.size,inv_pow,le_inv_mul_iff₀ (by positivity),le_sqrt (by positivity) hd.le,
    mul_pow,mul_pow _ (√k),sq_sqrt (by positivity)]
  linarith only [F.row_product.trans F.room_dim,
    show 0 ≤ k*L^82 by positivity]

lemma accuracy :
    2^20*p.ε*√k ≤ a*((2^150*L^20)⁻¹)^2 := by
  have hl := F.depth_pos
  have ha := F.pos
  have he := F.eps
  rw [inv_pow,←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have hh := F.row_product.trans (F.pieces.trans_le (min_le_right _ _))
  rw [div_pow,le_div_iff₀ (by positivity)] at hh
  rw [←sq_le_sq₀ (by positivity) ha.le,mul_pow,mul_pow,sq_sqrt (by positivity)]
  have he' := pow_le_pow_right₀ F.depth_one (show 80 ≤ 82 by decide)
  linarith only [hh,mul_le_mul_of_nonneg_left he' (show 0 ≤ k*p.ε^2 by positivity),
    show 0 ≤ k*L^82*p.ε^2 by positivity]

lemma horizons : (k:ℝ) ≤ exp L ∧ k*(p.d:ℝ) ≤ exp L := by
  rw [←F.size]
  have ht := F.in_dim
  have hd := F.dim
  constructor <;> nlinarith [F.high_exp]

end Field

end Beam

end LongTails.Proofs.PowerMarginPanel
