import LongTails.Algorithms.StrongGrowthSplitAcceleration
import LongTails.Proofs.RadiusFreeSherpaBasic
import LongTails.Proofs.StrongGrowthSplitPotential
import LongTails.Proofs.GapStrongGrowthExponential

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open LongTails.Proofs

lemma project_mem (p : Params) (hR : 0 ≤ p.R) (x : Space p) :
    ‖project p x - p.x0‖ ≤ p.R := by
  simpa [project] using norm_clip_le hR (x-p.x0)

lemma project_distance (p : Params) {u : Space p} (hu : ‖p.x0-u‖ ≤ p.R)
    (x : Space p) : ‖project p x-u‖ ≤ ‖x-u‖ := by
  have h := norm_clip_sub_le (le_trans (norm_nonneg _) hu)
    (u := u-p.x0) (by rwa [norm_sub_rev]) (x-p.x0)
  unfold project
  convert h using 2 <;> module

lemma slope_pos (p : Params) (hR : 0 < p.R) : 0 < slope p :=
  lt_of_lt_of_le (inv_pos.mpr hR) (le_max_right _ _)

lemma slope_radius (p : Params) (hR : 0 < p.R) : 1 ≤ slope p * p.R := by
  simpa [slope, hR.ne'] using mul_le_mul_of_nonneg_right
    (le_max_right p.L1 p.R⁻¹) hR.le

lemma scale_ge_one (p : Params) (hR : 0 < p.R) : 1 ≤ scale p := by
  have h := slope_radius p hR
  change 1 ≤ Real.sqrt _
  rw [Real.le_sqrt (by norm_num)] <;> nlinarith

lemma confidence_ge (p : Params) (hd : 0 < p.δ) (hd1 : p.δ < 1) :
    256 ≤ confidence p := by
  unfold confidence
  have h := Real.log_nonneg (show 1 ≤ 4/p.δ by rw [le_div_iff₀ hd]; linarith)
  linarith

lemma larger_slope (p : Params) (g : Space p → Space p) (hg : Continuous g)
    (h : ∀ x y, ‖g x-g y‖ ≤
      (p.L0 + p.L1 * sSup ((fun z => ‖g z‖) '' segment ℝ x y)) * ‖x-y‖) (x y) :
    ‖g x-g y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖g z‖) '' segment ℝ x y)) * ‖x-y‖ := by
  apply (h x y).trans
  have hs := le_csSup (RadiusFreeSherpa.segment_bddAbove hg x y)
    (show ‖g x‖ ∈ (fun z => ‖g z‖) '' segment ℝ x y from ⟨x, left_mem_segment .., rfl⟩)
  gcongr
  · exact (norm_nonneg _).trans hs
  · exact le_max_left _ _

lemma warm_depth (p : Params) {f : Space p → ℝ} {g : Space p → Space p}
    (hgrad : ∀ x, HasGradientAt f (g x) x) (hg : Continuous g)
    (hc : ConvexOn ℝ univ f) (h0 : 0 < p.L0) (hR : 0 < p.R)
    (hgs : ∀ x y, ‖g x-g y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖g z‖) '' segment ℝ x y)) * ‖x-y‖)
    (x u v : Space p) (hu : IsMinOn f univ u)
    (hp : ‖v-g x‖ ≤ ‖g x‖/8) (hlarge : threshold p < ‖v‖) :
    8 * (p.R / scale p) * ‖g x‖ ≤ ⟪g x,x-u⟫ := by
  have hS := slope_pos p hR
  have hJ := scale_ge_one p hR
  have hJ0 : 0 < scale p := by linarith
  have hnorm := norm_sub_norm_le v (g x)
  have hthr : 2*p.L0*Real.exp (16*scale p)/slope p ≤ ‖g x‖ := by
    unfold threshold at hlarge
    rw [div_lt_iff₀ hS] at hlarge
    rw [div_le_iff₀ hS]
    nlinarith [mul_le_mul_of_nonneg_right
      (show ‖v‖ ≤ 2*‖g x‖ by linarith [norm_nonneg (g x)]) hS.le]
  have hcut := SymmetricGeneralizedDescent.warmup_root_cut hgrad hg hc h0 hS hgs u x hu
    (show 1 ≤ 16*scale p by linarith) hthr
  have he : ⟪g x,u-x⟫ = -⟪g x,x-u⟫ := by rw [← inner_neg_right, neg_sub]
  rw [he] at hcut
  have hs := Real.sq_sqrt (show 0 ≤ 1+slope p*p.R by positivity)
  change scale p ^ 2 = _ at hs
  have hdist : 8*(p.R/scale p) ≤ 16*scale p/(2*slope p) := by
    field_simp
    nlinarith only [hs]
  have hm : f u ≤ f x := hu (mem_univ x)
  linarith [mul_le_mul_of_nonneg_right hdist (norm_nonneg (g x))]

end OracleTemplate.StrongGrowthSplit
