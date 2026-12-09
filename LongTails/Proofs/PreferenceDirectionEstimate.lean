import LongTails.Proofs.FiniteVarianceBatch
import Mathlib.Analysis.Normed.Module.Normalize

open MeasureTheory Set OracleTemplate.RobustGradient
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PreferenceDirectionEstimate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma aligned_normalize {g v : E} {u t : ℝ} (hg : g ≠ 0) (ht : 0 ≤ t)
    (hv : ‖v-g‖ ≤ u) (hproj : ‖g‖^2/2 ≤ ⟪g,v⟫)
    (ha : t ≤ ‖g‖/4) (hb : t*u ≤ ‖g‖^2/4) :
    t ≤ ⟪g,NormedSpace.normalize v⟫ := by
  have hg' := norm_pos_iff.mpr hg
  have hv' : v ≠ 0 := by
    rintro rfl; rw [inner_zero_right] at hproj; nlinarith only [hproj,sq_pos_of_pos hg']
  have hn : ‖v‖ ≤ u + ‖g‖ := by
    have hh := norm_add_le (v-g) g
    rw [sub_add_cancel] at hh
    linarith
  rw [NormedSpace.normalize,real_inner_smul_right,← div_eq_inv_mul,le_div_iff₀ (norm_pos_iff.mpr hv')]
  nlinarith only [hproj,mul_le_mul_of_nonneg_left hn ht,mul_le_mul_of_nonneg_right ha hg'.le,hb]

variable [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

lemma average_direction {W : Ω → E} (hW : Measurable W) {g : E} {D V : ℝ}
    (hg : (∫ z, W z ∂P) = g) (hD : ∀ z, ‖W z‖ ≤ D) (hV : (∫ z, ⟪g,W z⟫^2 ∂P) ≤ V)
    {n : ℕ} (hn : 0 < n) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let m := fun z : Fin n → Ω => (1/(n:ℝ)) • ∑ i, W (z i)
    (Measure.pi fun _ : Fin n => P).real {z | a < ‖m z - g‖ ∨ b < |⟪g,m z⟫-‖g‖^2|}
      ≤ 4*D^2/((n:ℝ)*a^2) + V/((n:ℝ)*b^2) := by
  intro m
  have hWi : Integrable W P := Integrable.of_bound hW.aestronglyMeasurable D (Filter.Eventually.of_forall hD)
  have hgn : ‖g‖ ≤ D := by
    rw [← hg]; simpa using norm_integral_le_of_norm_le_const (μ := P) (Filter.Eventually.of_forall hD)
  have hD0 := (norm_nonneg g).trans hgn
  have hnorm (z : Ω) : ‖W z-g‖ ≤ 2*D := (norm_sub_le _ _).trans (by linarith only [hD z,hgn])
  have hn2 (z : Ω) : ‖W z-g‖^2 ≤ (2*D)^2 := pow_le_pow_left₀ (norm_nonneg _) (hnorm z) 2
  have hni : Integrable (fun z => ‖W z-g‖^2) P := by
    apply Integrable.of_bound (((hW.sub measurable_const).norm).pow_const 2).aestronglyMeasurable ((2*D)^2)
    filter_upwards [] with z; simpa [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg (W z-g))] using hn2 z
  have hbatch := finite_mean_variance hW hWi g hni hg n hn
  have hvar := integral_mono hni (integrable_const (μ := P) ((2*D)^2)) hn2
  simp only [integral_const,Measure.real,measure_univ,ENNReal.toReal_one,one_smul] at hvar
  have h1 := norm_tail_le_second_moment hbatch.1 ha (hbatch.2.le.trans
    (div_le_div_of_nonneg_right hvar (Nat.cast_nonneg n)))
  let X := fun z => ⟪g,W z⟫
  have hm : Measurable X := (continuous_const.inner continuous_id).measurable.comp hW
  have hi : Integrable X P := hWi.const_inner g
  have hex : (∫ z, X z ∂P) = ‖g‖^2 := by dsimp [X]; rw [integral_inner (𝕜 := ℝ) hWi g,hg,real_inner_self_eq_norm_sq]
  have hx (z : Ω) : |X z| ≤ ‖g‖*D :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hD z) (norm_nonneg _))
  have hi2 : Integrable (fun z => X z^2) P := by
    apply Integrable.of_bound (hm.pow_const 2).aestronglyMeasurable ((‖g‖*D)^2)
    filter_upwards [] with z
    simpa [Real.norm_eq_abs,sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hx z) 2
  let M := ‖g‖^2
  have hID (z : Ω) : ‖X z-M‖^2 = X z^2 - (2*M)*X z + M^2 := by rw [Real.norm_eq_abs,sq_abs]; ring
  have hXi : Integrable (fun z => ‖X z-M‖^2) P := by
    simp_rw [hID]; exact (hi2.sub (hi.const_mul _)).add (integrable_const _)
  have hvt : (∫ z, ‖X z-M‖^2 ∂P) ≤ V := by
    simp_rw [hID]
    have hs : Integrable (fun z => X z^2 - (2*M)*X z) P := hi2.sub (hi.const_mul _)
    rw [integral_add hs (integrable_const _),integral_sub hi2 (hi.const_mul _),
      integral_const_mul,hex,integral_const]
    simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul]
    change (∫ z, X z^2 ∂P) ≤ V at hV
    dsimp [M]; nlinarith only [hV,sq_nonneg (‖g‖^2)]
  have hbatch' := finite_mean_variance hm hi M hXi hex n hn
  have h2 := norm_tail_le_second_moment hbatch'.1 hb (hbatch'.2.le.trans
    (div_le_div_of_nonneg_right hvt (Nat.cast_nonneg n)))
  have hid (z : Fin n → Ω) : ⟪g,m z⟫ = (1/(n:ℝ)) • ∑ i, X (z i) := by
    simp [m,X,real_inner_smul_right,inner_sum]
  have hs := measureReal_union_le (μ := Measure.pi fun _ : Fin n => P)
    {z | a < ‖m z - g‖} {z | b < |⟪g,m z⟫-‖g‖^2|}
  refine hs.trans (add_le_add ?_ ?_)
  · convert h1 using 1
    ring
  · simp_rw [hid,← Real.norm_eq_abs]
    convert h2 using 1
    ring

end LongTails.Proofs.PreferenceDirectionEstimate
