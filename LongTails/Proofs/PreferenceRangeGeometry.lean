import LongTails.Proofs.SphericalPreferenceDirection
import LongTails.Proofs.LocalPopulationModels

open MeasureTheory Metric Set Filter
open scoped Topology
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PreferenceRangeGeometry

open OracleTemplate.ZerothOrder

variable {d : ℕ} [NeZero d]
local notation "H" => EuclideanSpace ℝ (Fin d)
local notation "S" => sphere (0 : H) 1

lemma score_segment_drift {h : ℝ → ℝ} {u v w fmin B m M t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (hm : 0 ≤ m) (hmM : m ≤ M)
    (hmin : fmin ≤ u) (hv : v ≤ fmin + B) (hB : 0 ≤ B)
    (hmono : h w ≤ h ((1 - t) * u + t * v))
    (hlower : ∀ a b, min u v ≤ a → a ≤ b → b ≤ max u v →
      m * (b-a) ≤ h b - h a)
    (hupper : ∀ a b, fmin ≤ a → a ≤ b → b ≤ fmin + B →
      h b - h a ≤ M * (b-a)) :
    h w - h u ≤ t * (M * B - m * (u - fmin)) := by
  let e := (1 - t) * u + t * v
  have he : e - u = t * (v - u) := by dsimp [e]; ring
  have he' : e - v = (1-t) * (u - v) := by dsimp [e]; ring
  change h w ≤ h e at hmono
  rcases le_total v u with hvu | huv
  · have heu : e ≤ u := by nlinarith only [he, mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hvu)]
    have hve : v ≤ e := by nlinarith only [he', mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hvu)]
    have hl := hlower e u (by simpa [min_eq_right hvu] using hve) heu (le_max_left _ _)
    have heq : m * (u-e) = t * (m * (u-fmin) - m * (v-fmin)) := by
      dsimp [e]; ring
    have hterm := (mul_le_mul_of_nonneg_left (show v-fmin ≤ B by linarith) hm).trans
      (mul_le_mul_of_nonneg_right hmM hB)
    nlinarith only [hmono, hl, heq, mul_le_mul_of_nonneg_left hterm ht]
  · have hue : u ≤ e := by nlinarith only [he, mul_nonneg ht (sub_nonneg.mpr huv)]
    have hev : e ≤ v := by
      have h := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (sub_nonpos.mpr huv)
      linarith only [he', h]
    have hu := hupper u e hmin hue (hev.trans hv)
    have hterm : M * (v-u) ≤ M * B - m * (u-fmin) := by
      nlinarith only [mul_le_mul_of_nonneg_left hv (hm.trans hmM),
        mul_le_mul_of_nonneg_right hmM (sub_nonneg.mpr hmin)]
    rw [he] at hu
    nlinarith only [hmono, hu, mul_le_mul_of_nonneg_left hterm ht]

omit [NeZero d] in
lemma gradient_drift {F : H → ℝ} {g x z : H} {b : ℝ} (hd : HasGradientAt F g x)
    (hsec : ∀ t ∈ Ioc (0 : ℝ) 1, F (x + t • (z - x)) - F x ≤ t * b) :
    -b ≤ ⟪g, x - z⟫ := by
  have hd' : HasFDerivAt F ((InnerProductSpace.toDual ℝ H) g) (x + (0 : ℝ) • (z - x)) := by
    simpa using hd.hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => F (x + t • (z - x))) ⟪g, z - x⟫ 0 := by
    simpa [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
      hd'.comp_hasDerivAt 0 (((hasDerivAt_id (0 : ℝ)).smul_const (z-x)).const_add x)
  have hgz : ⟪g, z - x⟫ ≤ b := by
    apply le_of_tendsto hl.tendsto_slope_zero_right
    have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, hlt] with t ht ht'
    have ht0 : 0 < t := ht
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ ht0).2 (by simpa [mul_comm] using hsec t ⟨ht0, ht'.le⟩)
  rw [← neg_sub z x, inner_neg_right]
  linarith

lemma integrated_direction {F : H → ℝ} (hF : Continuous F) {g x w : H} {s : ℝ}
    (hg : HasGradientAt (ballSmooth F s) g x) (e : ℝ × S → ℝ)
    (he : Integrable e ((radialLaw d (NeZero.pos d)).toMeasure.prod (sphereLaw H : Measure S)))
    (hsec : ∀ t ∈ Ioc (0:ℝ) 1, ∀ v : ℝ × S,
      F (x + t • w + s • ballOffset v) - F (x + s • ballOffset v) ≤ t * e v) :
    ⟪g, w⟫ ≤ ∫ v, e v ∂(radialLaw d (NeZero.pos d)).toMeasure.prod (sphereLaw H : Measure S) := by
  have h := gradient_drift (z := x+w) hg (b := ∫ v, e v ∂(radialLaw d
    (NeZero.pos d)).toMeasure.prod (sphereLaw H : Measure S)) (by
    intro t ht
    rw [add_sub_cancel_left]
    have hx := ball_offset_continuous_integrable hF x s
    have hy := ball_offset_continuous_integrable hF (x+t • w) s
    have hi := integral_mono (hy.sub hx) (he.const_mul t) (hsec t ht)
    dsimp only [Pi.sub_apply] at hi
    rw [integral_sub hy hx, integral_const_mul] at hi
    exact hi)
  rw [sub_add_cancel_left, inner_neg_right] at h
  linarith

lemma score_increment {score : ℝ → ℝ} {y w t v e m M : ℝ}
    (ht : 0 ≤ t) (he : 0 ≤ e) (hm : 0 ≤ m) (hmM : m ≤ M)
    (hstep : w-y ≤ t*(v+e))
    (hdown : w ≤ y → m*(y-w) ≤ score y - score w)
    (hup : y ≤ w → score w - score y ≤ M*(w-y)) :
    score w - score y ≤ t*(m*v + (M-m)*max v 0 + M*e) := by
  have hu := mul_le_mul_of_nonneg_right hmM he
  have hv := mul_le_mul_of_nonneg_left (le_max_left v 0) (sub_nonneg.mpr hmM)
  have hz := mul_nonneg (sub_nonneg.mpr hmM) (le_max_right v 0)
  rcases le_total w y with h | h
  · have h1 := mul_le_mul_of_nonneg_left hstep hm
    nlinarith only [hdown h, h1, mul_le_mul_of_nonneg_left hu ht, mul_nonneg ht hz]
  · have h1 := mul_le_mul_of_nonneg_left hstep (hm.trans hmM)
    nlinarith only [hup h, h1, mul_le_mul_of_nonneg_left hv ht]

lemma extrapolated_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {C : Set E} {f : E → ℝ} (hf : ConvexOn ℝ C f)
    {y w : E} (hy : y ∈ C) (h2 : (2:ℝ) • y ∈ C) (hw : w ∈ C)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) :
    f (y + t • w) - f y ≤ t * (f w + f ((2:ℝ) • y) - 2*f y) := by
  let z := (1/2:ℝ) • ((2:ℝ) • y) + (1/2:ℝ) • w
  have hz : z ∈ C := hf.1 h2 hw (by norm_num) (by norm_num) (by norm_num)
  have h1 := hf.2 h2 hw (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num : 0 ≤ (1/2:ℝ)) (by norm_num)
  change f z ≤ (1/2 : ℝ) * f ((2:ℝ) • y) + (1/2 : ℝ) * f w at h1
  have h := hf.2 hy hz (by linarith : 0 ≤ 1-2*t) (by linarith : 0 ≤ 2*t) (by ring)
  have heq : (1-2*t) • y + (2*t) • z = y + t • w := by dsimp [z]; module
  rw [heq] at h
  simp only [smul_eq_mul] at h
  nlinarith only [h, mul_le_mul_of_nonneg_left h1 ht]

end LongTails.Proofs.PreferenceRangeGeometry
