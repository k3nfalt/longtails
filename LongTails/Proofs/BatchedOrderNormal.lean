import LongTails.Proofs.SymmetricReverseFisherGaussian
import MathlibExt.Probability.BerryEsseen

open MeasureTheory ProbabilityTheory Set

namespace LongTails.Proofs.BatchedOrderNormal

lemma normal_half : (gaussianReal 0 1).real (Iic 0) = 1 / 2 := by
  let μ := gaussianReal 0 1
  let _ : NullSingletonClass μ := nullSingletonClass_gaussianReal one_ne_zero
  have hm : μ.map (fun x : ℝ => -x) = μ := by simp [μ, gaussianReal_map_neg]
  have hs : (fun x : ℝ => -x) ⁻¹' (Iic 0) = Ici 0 := by ext x; simp
  have he : μ.real (Iic 0) = μ.real (Ici 0) := by
    conv_lhs => rw [← hm]
    rw [measureReal_def, Measure.map_apply (by fun_prop) measurableSet_Iic, hs]
    rfl
  rw [← measureReal_congr (Ioi_ae_eq_Ici (μ := μ)), ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic] at he
  change μ.real (Iic 0) = _
  linarith

lemma normal_margin {z : ℝ} (hz : 0 ≤ z) :
    (gaussianReal 0 1).real (Iic (-z)) ≤ 1 / 2 - min z 1 / 6 := by
  let t := min z 1
  have ht : 0 ≤ t := le_min hz zero_le_one
  have ht1 : t ≤ 1 := min_le_right _ _
  have hnt : -t ≤ 0 := neg_nonpos.mpr ht
  have hd : t / 6 ≤ (gaussianReal 0 1).real (Ioc (-t) 0) := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
      ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg _ _ _))]
    have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ) / 6) (Ioc (-t) 0) :=
      integrableOn_const measure_Ioc_lt_top.ne
    have hm := setIntegral_mono_on hconst (integrable_gaussianPDFReal 0 1).integrableOn
      measurableSet_Ioc (fun x hx => by
        have hx1 : x ∈ Icc (-1 : ℝ) 0 := ⟨by linarith [hx.1], hx.2⟩
        have hh := SymmetricReverseFisherGaussian.gaussian_density_lower_unit hx1
        nlinarith [mul_nonneg (sub_nonneg.mpr hx1.1) (show 0 ≤ 1 - x by linarith [hx1.2])])
    simpa [setIntegral_const, Real.volume_real_Ioc_of_le hnt, smul_eq_mul, div_eq_mul_inv] using hm
  have hu := measureReal_union (μ := gaussianReal 0 1)
    (Iic_disjoint_Ioc (a := -t) (b := -t) (c := 0) le_rfl) measurableSet_Ioc
  rw [Iic_union_Ioc_eq_Iic hnt, normal_half] at hu
  refine (measureReal_mono (μ := gaussianReal 0 1)
    (Iic_subset_Iic.mpr (neg_le_neg (min_le_left z 1))) (measure_ne_top _ _)).trans ?_
  change _ ≤ 1 / 2 - t / 6
  linarith

lemma sum_margin {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : ℕ → Ω → ℝ) (hm : ∀ i, Measurable (X i)) (hi : iIndepFun X P)
    (hid : ∀ i, IdentDistrib (X i) (X 0) P P) (h3 : MemLp (X 0) 3 P)
    (h0 : ∫ ω, X 0 ω ∂P = 0) (hv : 0 < Var[X 0; P]) {b : ℕ} (hb : 0 < b)
    {z : ℝ} (hz : 0 ≤ z) (hz2 : z ≤ 2)
    (herr : 1008 * (∫ ω, |X 0 ω| ^ 3 ∂P) ≤
      z * (Real.sqrt (Var[X 0; P]) ^ 3 * Real.sqrt (b : ℝ))) :
    P.real {ω | (∑ j ∈ Finset.range b, X j ω) / Real.sqrt (b * Var[X 0; P]) ≤ -z} ≤
      1 / 2 - z / 24 := by
  have he := MathlibExt.Probability.BerryEsseenWanted.berry_esseen_explicit
    X hm hi hid h3 h0 hv b hb (-z)
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic] at he
  have hden : 0 < Real.sqrt (Var[X 0; P]) ^ 3 * Real.sqrt (b : ℝ) := by positivity
  have hfrac : 42 * (∫ ω, |X 0 ω| ^ 3 ∂P) /
      (Real.sqrt (Var[X 0; P]) ^ 3 * Real.sqrt (b : ℝ)) ≤ z / 24 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hdiff := (abs_le.mp he).2.trans hfrac
  have hn := normal_margin hz
  have hzmin : z / 2 ≤ min z 1 := le_min (by linarith) (by linarith)
  change P.real {ω | (∑ j ∈ Finset.range b, X j ω) / Real.sqrt (b * Var[X 0; P]) ≤ -z} -
    (gaussianReal 0 1).real (Iic (-z)) ≤ _ at hdiff
  linarith

end LongTails.Proofs.BatchedOrderNormal
