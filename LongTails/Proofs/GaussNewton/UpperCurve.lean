import LongTails.Proofs.GaussNewtonPLSlope
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Set Metric Filter
open scoped RealInnerProductSpace Topology

namespace GaussNewton.Upper

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [FiniteDimensional ℝ E] in
private theorem smooth_distance_derivative (x z : E) {e : ℝ} (he : 0 < e) :
    HasFDerivAt (fun y ↦ Real.sqrt (‖y - x‖ ^ 2 + e ^ 2))
      ((Real.sqrt (‖z - x‖ ^ 2 + e ^ 2))⁻¹ • innerSL ℝ (z - x)) z := by
  have hpos : 0 < ‖z - x‖ ^ 2 + e ^ 2 := by positivity
  have h := ((((hasFDerivAt_id z).sub_const x).norm_sq).add_const (e ^ 2)).sqrt hpos.ne'
  convert! h using 1
  ext v
  simp [smul_apply]
  ring

theorem level_of_slope (g : E → ℝ) (hg : Continuous g) (x : E) {t a : ℝ}
    (ht : t < g x) (ha : 0 < a)
    (hs : ∀ z, t < g z → g z ≤ g x → ∃ D : E →L[ℝ] ℝ, HasFDerivAt g D z ∧ a ≤ ‖D‖) :
    ∃ z, g z = t ∧ dist z x ≤ (g x - t) / a := by
  let R := (g x - t) / a
  have hR : 0 < R := div_pos (sub_pos.mpr ht) ha
  have hRa : a * R = g x - t := by dsimp [R]; field_simp
  let B := closedBall x R
  have hB : IsCompact B := isCompact_closedBall x R
  have hx : x ∈ B := mem_closedBall_self hR.le
  by_contra! hnone
  have habove (z : E) (hz : z ∈ B) : t < g z := by
    by_contra! hlow
    obtain ⟨y, hy, hyt⟩ := (convex_closedBall x R).isPreconnected.intermediate_value
      hz hx hg.continuousOn (show t ∈ Icc (g z) (g x) from ⟨hlow, ht.le⟩)
    exact (not_lt_of_ge (mem_closedBall.mp hy)) (hnone y hyt)
  obtain ⟨w, hw, hwmin⟩ := hB.exists_isMinOn ⟨x, hx⟩ hg.continuousOn
  let e := (g w - t) / (2 * a)
  have he : 0 < e := div_pos (sub_pos.mpr (habove w hw)) (by positivity)
  have hea : a * e = (g w - t) / 2 := by dsimp [e]; field_simp
  let d (y : E) := Real.sqrt (‖y - x‖ ^ 2 + e ^ 2)
  let H (y : E) := g y + a * d y
  have hH : Continuous H := hg.add (continuous_const.mul (by dsimp [d]; fun_prop))
  obtain ⟨z, hz, hzmin⟩ := hB.exists_isMinOn ⟨x, hx⟩ hH.continuousOn
  have hcomp : g z + a * d z ≤ g x + a * e := by
    simpa [H, d, Real.sqrt_sq he.le] using hzmin hx
  have hd2 : d z ^ 2 = ‖z - x‖ ^ 2 + e ^ 2 := Real.sq_sqrt (by positivity)
  have hdn : 0 ≤ d z := Real.sqrt_nonneg _
  have hde : e ≤ d z := by nlinarith [sq_nonneg ‖z - x‖]
  have hdr : ‖z - x‖ < d z := by nlinarith [norm_nonneg (z - x), sq_pos_of_pos he]
  have hzg : g z ≤ g x := by linarith [mul_le_mul_of_nonneg_left hde ha.le]
  have hzi : dist z x < R := by
    rw [dist_eq_norm]
    by_contra! hge
    have hm : g w ≤ g z := hwmin hz
    have hle := mul_le_mul_of_nonneg_left (hge.trans hdr.le) ha.le
    linarith [habove w hw]
  have hloc := hzmin.isLocalMin (mem_of_superset (Metric.ball_mem_nhds z (sub_pos.mpr hzi))
    (show ball z (R - dist z x) ⊆ B by
      intro y hy
      exact mem_closedBall.mpr (by linarith [mem_ball.mp hy, dist_triangle y z x])))
  obtain ⟨D, hD, hslope⟩ := hs z (habove z hz) hzg
  have hd := (smooth_distance_derivative x z he).const_mul a
  have hzero := hloc.hasFDerivAt_eq_zero (hD.add hd)
  have heq := add_eq_zero_iff_eq_neg.mp hzero
  have hdpos := he.trans_le hde
  have hnorm : ‖D‖ = a * ((d z)⁻¹ * ‖z - x‖) := by
    rw [heq, norm_neg, norm_smul, norm_smul, innerSL_apply_norm]
    simp [d, Real.norm_eq_abs, abs_of_pos ha, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hsmall : (d z)⁻¹ * ‖z - x‖ < 1 := by
    rw [mul_comm, ← div_eq_mul_inv, div_lt_one hdpos]
    exact hdr
  linarith [mul_lt_mul_of_pos_left hsmall ha]

theorem descent_curve (F : E → Y) (J : E → E →L[ℝ] Y) (x : E) {μ c b : ℝ}
    (hF : ∀ y, HasFDerivAt F (J y) y) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hcb : c ≤ b) (hb : b < ‖F x‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ * (‖F y‖ ^ 2 - c ^ 2) ≤ ‖(J y).adjoint (F y)‖ ^ 2) :
    ∃ z, ‖F z‖ = b ∧ ‖z - x‖ ≤
      (Real.sqrt (‖F x‖ ^ 2 - c ^ 2) - Real.sqrt (b ^ 2 - c ^ 2)) / Real.sqrt μ := by
  let g (y : E) := Real.sqrt (‖F y‖ ^ 2 - c ^ 2)
  let t := Real.sqrt (b ^ 2 - c ^ 2)
  have hbn := hc.trans hcb
  have hb2 : 0 ≤ b ^ 2 - c ^ 2 := by nlinarith
  have ht : t < g x := Real.sqrt_lt_sqrt hb2 (by nlinarith [norm_nonneg (F x)])
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun y ↦ (hF y).continuousAt)
  have hgc : Continuous g := by dsimp [g]; fun_prop
  have hs (z : E) (hz : t < g z) (hl : g z ≤ g x) :
      ∃ D : E →L[ℝ] ℝ, HasFDerivAt g D z ∧ Real.sqrt μ ≤ ‖D‖ := by
    have hgz : 0 < g z := (Real.sqrt_nonneg _).trans_lt hz
    have hpos : 0 < ‖F z‖ ^ 2 - c ^ 2 := Real.sqrt_pos.mp hgz
    have hp : ‖F z‖ ≤ ‖F x‖ := by
      have hh := (Real.sqrt_le_sqrt_iff (by nlinarith [norm_nonneg (F x)] :
        0 ≤ ‖F x‖ ^ 2 - c ^ 2)).mp hl
      nlinarith [norm_nonneg (F z), norm_nonneg (F x)]
    let D := (g z)⁻¹ • innerSL ℝ ((J z).adjoint (F z))
    refine ⟨D, ?_, ?_⟩
    · have hd := (((hF z).norm_sq).sub_const (c ^ 2)).sqrt hpos.ne'
      convert hd using 1
      rw [ContinuousLinearMap.innerSL_apply_comp]
      ext v
      simp [D, g, smul_apply, smul_eq_mul]
      ring
    · have hsq : (Real.sqrt μ * g z) ^ 2 ≤ ‖(J z).adjoint (F z)‖ ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hμ.le, show g z ^ 2 = _ from Real.sq_sqrt hpos.le]
        exact hPL z hp
      have hn := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) hgz.le) (norm_nonneg _)).mp hsq
      dsimp only [D]
      rw [norm_smul, innerSL_apply_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hgz),
        mul_comm, ← div_eq_mul_inv]
      exact (le_div_iff₀ hgz).mpr hn
  obtain ⟨z, hz, hr⟩ := level_of_slope g hgc x ht (Real.sqrt_pos.mpr hμ) hs
  have hzb : ‖F z‖ ≤ b := by
    by_contra! hlt
    exact (Real.sqrt_lt_sqrt hb2 (by nlinarith : b ^ 2 - c ^ 2 < ‖F z‖ ^ 2 - c ^ 2)).ne hz.symm
  let R := (g x - t) / Real.sqrt μ
  have hR : 0 ≤ R := div_nonneg (sub_nonneg.mpr ht.le) (Real.sqrt_nonneg _)
  obtain ⟨w, hw, heq⟩ := (convex_closedBall x R).isPreconnected.intermediate_value
    (mem_closedBall.mpr hr) (mem_closedBall_self hR) hFc.norm.continuousOn
    (show b ∈ Icc ‖F z‖ ‖F x‖ from ⟨hzb, hb.le⟩)
  exact ⟨w, heq, by simpa [dist_eq_norm] using mem_closedBall.mp hw⟩

theorem floor_attained (F : E → Y) (J : E → E →L[ℝ] Y) (x : E) {μ c : ℝ}
    (hF : ∀ y, HasFDerivAt F (J y) y) (hμ : 0<μ) (hc : 0≤c) (hfloor : ∀ y, c ≤ ‖F y‖)
    (hPL : ∀ y, ‖F y‖ ≤ ‖F x‖ → μ*(‖F y‖^2-c^2) ≤ ‖(J y).adjoint (F y)‖^2) :
    IsLeast (Set.range fun y ↦ ‖F y‖) c ∧
      infDist x {y | ‖F y‖=c} ≤ Real.sqrt (‖F x‖^2-c^2)/Real.sqrt μ := by
  have hex : ∃ z, ‖F z‖=c ∧ ‖z-x‖ ≤ Real.sqrt (‖F x‖^2-c^2)/Real.sqrt μ := by
    rcases eq_or_lt_of_le (hfloor x) with hh|hh
    · exact ⟨x,hh.symm,by simp [hh]⟩
    · simpa using descent_curve F J x hF hμ hc le_rfl hh hPL
  obtain ⟨z,hz,hd⟩ := hex
  refine ⟨⟨⟨z,hz⟩,?_⟩,?_⟩
  · rintro _ ⟨y,rfl⟩; exact hfloor y
  · apply (infDist_le_dist_of_mem (show z ∈ {y | ‖F y‖=c} from hz)).trans
    simpa only [dist_eq_norm, norm_sub_rev] using hd

end GaussNewton.Upper
