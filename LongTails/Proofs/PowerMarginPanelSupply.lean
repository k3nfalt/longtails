import LongTails.Proofs.PowerMarginPanelField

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

lemma large : 2^881*L^96 ≤ M := by
  have hκ := F.signal_pos
  have hε := F.eps
  have ha := F.pos
  have hl := F.depth_pos
  have hd := F.dim_pos
  have ht : 0 < D^(1+p.β) := rpow_pos_of_pos hd _
  have he := F.lowerCall.trans_le F.upperCall
  rw [div_div,div_lt_div_iff₀ (by positivity) (by positivity)] at he
  have hu := mul_le_mul_of_nonneg_left (rpow_le_rpow hε.le
    (show p.ε ≤ a by linarith [F.lower]) F.b.le) hκ.le
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu 2)
    (show 0 ≤ D^(1+p.β)*2^1000*L^96 by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < D^(1+p.β)*(p.κ*p.ε^p.β)^2 by positivity)
  linarith only [hw,he]

lemma room : 2^660*L^82 ≤ M := by
  exact le_trans (mul_le_mul (by norm_num)
    (pow_le_pow_right₀ F.depth_one (show 82 ≤ 96 by decide)) (by positivity) (by positivity))
      F.large

lemma count : (k:ℝ) ≤ M/(2^660*L^82) := by
  have hu := F.depth_pos
  have hm : 0 ≤ M := le_trans (by positivity) F.room
  rw [F.rows]
  exact Nat.floor_le (by positivity)

lemma nz : 1 ≤ k := by
  have hL := F.depth_pos
  rw [F.rows]
  apply Nat.le_floor
  rw [Nat.cast_one,one_le_div (by positivity)]
  exact F.room

lemma supply : M ≤ 2^661*L^82*k := by
  have hu := F.depth_pos
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast F.nz
  have hh : M/(2^660*L^82) < k+1 := by rw [F.rows]; exact Nat.lt_floor_add_one _
  have he := (div_le_iff₀ (by positivity)).mp
    (show M/(2^660*L^82) ≤ 2*k by linarith only [hk,hh])
  linarith only [he]

lemma room_dim : M ≤ D := by
  rw [F.pieces]
  exact min_le_left _ _

lemma in_dim : k ≤ D := F.count.trans ((div_le_self
  (le_trans (by have := F.depth_pos; positivity) F.room)
  (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ F.depth_one))).trans F.room_dim)

lemma many : 2^60*L^5 ≤ k*D := by
  have hk : 1 ≤ (k:ℝ) := by exact_mod_cast F.nz
  have hl := F.depth_pos
  refine le_trans ?_ (le_mul_of_one_le_left F.dim_pos.le hk)
  exact (mul_le_mul (by norm_num) (pow_le_pow_right₀ F.depth_one (show 5 ≤ 82 by decide))
    (by positivity) (by positivity)).trans (F.room.trans F.room_dim)

end Field

end Beam

end LongTails.Proofs.PowerMarginPanel
