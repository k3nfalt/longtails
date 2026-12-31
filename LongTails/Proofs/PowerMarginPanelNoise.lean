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

lemma identity_noise : (noise p a)^2 * D^p.β = (p.κ*a^p.β)^2 := by
  have hd := F.dim_pos
  rw [noise,amp,←F.size,mul_pow,div_rpow F.pos.le (by positivity),div_pow,
    ←rpow_mul_natCast (by positivity : 0 ≤ √D),mul_comm p.β (↑(2:ℕ):ℝ),
    rpow_natCast_mul (by positivity : 0 ≤ √D),sq_sqrt hd.le]
  field_simp

lemma calls :
    2^60*L^9*n*(1024*L^2*noise p a)^2 ≤ k*D := by
  have hd := F.dim_pos
  have hl := F.depth_pos
  have hκ := F.signal_pos
  have ha := F.pos
  have hn := F.toBeam.noise_pos
  have he := F.upperCall
  rw [le_div_iff₀ (by positivity),rpow_add hd,rpow_one] at he
  have hf := he.trans (mul_le_mul_of_nonneg_left F.supply (show 0 ≤ D*D^p.β by positivity))
  rw [←F.identity_noise] at hf
  have hu : 2^339*L^14*n*(noise p a)^2 ≤ D*k := by
    apply le_of_mul_le_mul_left _ (show 0 < 2^661*L^82*D^p.β by positivity)
    linarith only [hf]
  have hv : 2^80*L^13 ≤ 2^339*L^14 := mul_le_mul (by norm_num)
    (pow_le_pow_right₀ F.depth_one (by decide)) (by positivity) (by positivity)
  linarith only [hu,mul_le_mul_of_nonneg_right hv (show 0 ≤ n*(noise p a)^2 by positivity)]

end Field

end Beam

end LongTails.Proofs.PowerMarginPanel
