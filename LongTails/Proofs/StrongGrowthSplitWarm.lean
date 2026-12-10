import LongTails.Proofs.StrongGrowthSplitGeometry
import LongTails.Proofs.StrongGrowthSplitDrift

open MeasureTheory Set
open scoped RealInnerProductSpace

namespace OracleTemplate.StrongGrowthSplit

open LongTails.Setups.StrongGrowthGeneralizedConvex
open LongTails.Proofs

lemma warm_gap (p : Params) {f : Space p → ℝ}
    (hg : ∀ x, HasGradientAt f (gradient f x) x)
    (hc : ConvexOn ℝ univ f) (h0 : 0 < p.L0) (hR : 0 < p.R)
    (u x v : Space p) (hx : ‖x-u‖ ≤ 2*p.R)
    (hp : ‖v-gradient f x‖ ≤ ‖gradient f x‖/8) (hv : ‖v‖ ≤ threshold p) :
    initialWeight p * (f x-f u) ≤ p.R^2 := by
  have hG := norm_sub_norm_le (gradient f x) v
  rw [norm_sub_rev (gradient f x) v] at hG
  have hS := slope_pos p hR
  have hsr := slope_radius p hR
  have he := Real.exp_pos (16*scale p)
  have hgs : ‖gradient f x‖ * slope p ≤ 8*p.L0*Real.exp (16*scale p) := by
    unfold threshold at hv
    rw [le_div_iff₀ hS] at hv
    have := mul_le_mul_of_nonneg_right
      (show ‖gradient f x‖ ≤ 2*‖v‖ by linarith [norm_nonneg v]) hS.le
    nlinarith only [this,hv]
  have hs := Gradient.convex_support hc hg x u
  have hI : ⟪gradient f x,u-x⟫ = -⟪gradient f x,x-u⟫ := by rw [← inner_neg_right, neg_sub]
  rw [hI] at hs
  have hgap : f x-f u ≤ 2*p.R*‖gradient f x‖ := by
    have := (real_inner_le_norm (gradient f x) (x-u)).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
    linarith
  have hh : ‖gradient f x‖ ≤ 8*p.R*p.L0*Real.exp (16*scale p) := by
    nlinarith only [mul_le_mul_of_nonneg_right hgs hR.le,
      mul_le_mul_of_nonneg_left hsr (norm_nonneg (gradient f x))]
  unfold initialWeight
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  nlinarith only [hgap, mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*p.R by positivity),
    mul_nonneg (mul_nonneg (sq_nonneg p.R) h0.le) he.le]

lemma warm_scales {G P h : ℝ} (hg : 0 ≤ G) (hp : 0 < P) (hh : 0 ≤ h)
    (hcomp : 7*G/8 ≤ P) (hcomp' : P ≤ 9*G/8) :
    h/2 ≤ h/P*G ∧ h/P*G ≤ 5*h/4 := by
  have he := div_mul_cancel₀ h hp.ne'
  have hp' := div_nonneg hh hp.le
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hcomp' hp', he, mul_nonneg hp' hg]
  · nlinarith only [mul_le_mul_of_nonneg_left hcomp hp', he, hh]

lemma warm_mean_step (p : Params) {f : Space p → ℝ} {g : Space p → Space p}
    (hg : ∀ x, HasGradientAt f (g x) x) (hcont : Continuous g) (hc : ConvexOn ℝ univ f)
    (h0 : 0 < p.L0) (hR : 0 < p.R)
    (hgs : ∀ x y, ‖g x-g y‖ ≤
      (p.L0 + slope p * sSup ((fun z => ‖g z‖) '' segment ℝ x y)) * ‖x-y‖)
    (u x v : Space p) (hmin : IsMinOn f univ u) (hu : ‖p.x0-u‖ ≤ p.R)
    (hp : ‖v-g x‖ ≤ ‖g x‖/8) (hv : threshold p < ‖v‖)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (m : Ω → Space p) (hmeas : Measurable m) (hi : Integrable m P)
    (hi2 : Integrable (fun ξ => ‖m ξ‖^2) P) (hmean : (∫ ξ, m ξ ∂P) = g x)
    (hraw : (∫ ξ, ‖m ξ‖^2 ∂P) ≤ 4*‖g x‖^2) :
    let h := p.R/scale p
    let s := h/‖v‖
    Integrable (fun ξ => ‖project p (x - s • m ξ)-u‖^2) P ∧
    (∫ ξ, ‖project p (x - s • m ξ)-u‖^2 ∂P) ≤ ‖x-u‖^2-h^2 := by
  let h := p.R/scale p
  let s := h/‖v‖
  have hJ := scale_ge_one p hR
  have hS := slope_pos p hR
  have hh : 0 ≤ h := div_nonneg hR.le (by linarith)
  have hv' : 0 < ‖v‖ := lt_trans (by unfold threshold; positivity) hv
  have hr := norm_sub_norm_le (g x) v
  rw [norm_sub_rev (g x) v] at hr
  have hl := norm_sub_norm_le v (g x)
  have hs := warm_scales (norm_nonneg (g x)) hv' hh (by linarith) (by linarith)
  have hdepth := warm_depth p hg hcont hc h0 hR hgs x u v hmin hp hv
  have hb := StrongGrowthSplitDrift.independent_scale_distance m hi hi2 hmean hraw
    (div_nonneg hh hv'.le) hh hs.1 hdepth hs.2
  have hpt (ξ : Ω) := pow_le_pow_left₀ (norm_nonneg _) (project_distance p hu (x-s • m ξ)) 2
  have hm : Measurable (fun ξ => project p (x-s • m ξ)) := by
    have hx : Measurable (fun ξ : Ω => x-s • m ξ) :=
      (measurable_const : Measurable (fun _ : Ω => x)).sub (hmeas.const_smul s)
    have hd : Measurable (fun ξ : Ω => x-s • m ξ-p.x0) := hx.sub_const p.x0
    have hclip := (measurable_clip (E := Space p) p.R).comp hd
    exact hclip.const_add p.x0
  have hI : Integrable (fun ξ => ‖project p (x-s • m ξ)-u‖^2) P := hb.1.mono'
    ((hm.sub measurable_const).norm.pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt ξ)
  exact ⟨hI, (integral_mono hI hb.1 hpt).trans hb.2⟩

end OracleTemplate.StrongGrowthSplit
