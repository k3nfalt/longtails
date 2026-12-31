import LongTails.Proofs.PowerMarginErosion

open Real MeasureTheory ProbabilityTheory Finset
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def tail (v : E) := {x | 1/16 < ⟪v,x⟫}

omit [FiniteDimensional ℝ E] in
lemma tail_meas (v : E) : MeasurableSet (tail v) :=
  measurableSet_lt measurable_const (by fun_prop)

lemma tail_mass {v : E} (hv : ‖v‖ = 1) : 1/4 ≤ (stdGaussian E).real (tail v) := by
  have hmap {a : E} (ha : ‖a‖ = 1) (S : Set ℝ) (hS : MeasurableSet S) :
      (stdGaussian E).real {x | ⟪a,x⟫ ∈ S} = (gaussianReal 0 1).real S := by
    have he := gaussian_projection a
    rw [ha,one_pow,Real.toNNReal_one] at he
    rw [←he,measureReal_def,measureReal_def,Measure.map_apply (by fun_prop) hS]
    rfl
  have ht : (stdGaussian E).real (tail (-v)) = (stdGaussian E).real (tail v) :=
    (hmap (by simpa using hv : ‖-v‖ = 1) _ (measurableSet_Ioi (a:=1/16))).trans
      (hmap hv _ measurableSet_Ioi).symm
  have h := GaussianFacts.large_prob 1 one_ne_zero 0 (1/8) (by norm_num)
  rw [← hmap hv _ (measurableSet_le measurable_const (by fun_prop))] at h
  have hs : {x : E | ⟪v,x⟫ ∈ {y : ℝ | 1/8 ≤ |0+y|}} ⊆ tail (-v) ∪ tail v := by
    intro x hx
    simp only [Set.mem_ofPred_eq,zero_add] at hx
    simp only [tail,Set.mem_union,Set.mem_ofPred_eq,inner_neg_left]
    rcases le_abs.mp hx with h|h
    · right; linarith
    · left; linarith
  have hm := (measureReal_mono (μ:=stdGaussian E) hs).trans (measureReal_union_le _ _)
  rw [ht] at hm
  norm_num at h hm
  linarith

noncomputable def slice (v : E) (f : E → ℝ) (y : E) :=
  ∫ x, f (redraw v (x,y)) ∂stdGaussian E

lemma slices {v : E} (hv : ‖v‖ = 1) {f : E → ℝ} (hm : Measurable f)
    (hf : Integrable f (stdGaussian E)) :
    Integrable (slice v f) (stdGaussian E) ∧
    (∫ y, slice v f y ∂stdGaussian E) = ∫ x, f x ∂stdGaussian E := by
  have h : MeasurePreserving (redraw v) ((stdGaussian E).prod (stdGaussian E))
      (stdGaussian E) := ⟨by unfold redraw; fun_prop,redraw_map v hv⟩
  have hi := integrable_map_measure (μ:=(stdGaussian E).prod (stdGaussian E)) hm.aestronglyMeasurable h.measurable.aemeasurable
  rw [h.map_eq] at hi
  refine ⟨(hi.mp hf).integral_prod_right,?_⟩
  have he := integral_map (μ:=(stdGaussian E).prod (stdGaussian E)) h.measurable.aemeasurable hm.aestronglyMeasurable
  rw [h.map_eq] at he
  exact (integral_prod_symm _ (hi.mp hf)).symm.trans he.symm

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma redraw_inner {v : E} (hv : ‖v‖ = 1) (x y : E) :
    ⟪v,redraw v (x,y)⟫ = ⟪v,y⟫ := by
  simp only [redraw,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    hv,one_pow,mul_one,add_sub_cancel]

lemma slices_tail {v : E} (hv : ‖v‖ = 1) {f : E → ℝ} (hm : Measurable f)
    (hf : Integrable f (stdGaussian E)) :
    (∫ y in tail v, slice v f y ∂stdGaussian E) = ∫ x in tail v, f x ∂stdGaussian E := by
  have h := (slices hv (hm.indicator (tail_meas v)) (hf.indicator (tail_meas v))).2
  rw [integral_indicator (tail_meas v)] at h
  rw [←integral_indicator (tail_meas v) (f:=slice v f)]
  rw [←h]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ tail v
  · rw [Set.indicator_of_mem hy]
    unfold slice
    exact integral_congr_ae (ae_of_all _ fun x => (Set.indicator_of_mem
      (show redraw v (x,y) ∈ tail v by simpa [tail,redraw_inner hv] using hy) f).symm)
  · rw [Set.indicator_of_notMem hy]
    unfold slice
    have he (x : E) : (tail v).indicator f (redraw v (x,y)) = 0 :=
      Set.indicator_of_notMem (by simpa [tail,redraw_inner hv] using hy) f
    simp [he]

end LongTails.Proofs.PowerMarginErosion
