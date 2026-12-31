import LongTails.Proofs.PowerMarginPanelRows

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

open PowerMarginWindows PowerMarginErosion SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma keep {f : E → ℝ} (hf : Light f) {S : Set E} (hs : MeasurableSet S)
    {v : E} (hv : ‖v‖ = 1) (he : ∀ x y, f (redraw v (x,y)) = f x)
    {c : ℝ} (h : ∀ x, (stdGaussian E).real {y | redraw v (x,y) ∈ S} ≤ c) :
    (∫ x in S, f x ∂stdGaussian E) ≤ c*(∫ x, f x ∂stdGaussian E) := by
  have hm := hf.meas.indicator hs
  let g (p : E × E) := S.indicator f (redraw v p)
  have hi : Integrable g ((stdGaussian E).prod (stdGaussian E)) := by
    have hi := hf.integrable.indicator hs (μ:=stdGaussian E)
    rw [←redraw_map v hv] at hi
    exact hi.comp_measurable (by unfold redraw; fun_prop)
  have ht := integral_map (μ:=(stdGaussian E).prod (stdGaussian E))
    (by unfold redraw; fun_prop : AEMeasurable (redraw v) _) hm.aestronglyMeasurable
  rw [redraw_map v hv,integral_indicator hs,integral_prod _ hi] at ht
  rw [ht,←integral_const_mul]
  apply integral_mono hi.integral_prod_left (hf.integrable.const_mul _)
  intro x
  let T := {y | redraw v (x,y) ∈ S}
  have hT : MeasurableSet T := hs.preimage
    (show Measurable (fun y => redraw v (x,y)) by unfold redraw; fun_prop)
  have h₀ (y : E) : S.indicator f (redraw v (x,y)) = T.indicator (fun _ => f x) y := by
    by_cases hy : y ∈ T
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem (show redraw v (x,y) ∈ S from hy),he]
    rw [Set.indicator_of_notMem hy,Set.indicator_of_notMem
      (show redraw v (x,y) ∉ S from hy)]
  change (∫ y, g (x,y) ∂stdGaussian E) ≤ c * f x
  simp only [g,h₀]
  rw [integral_indicator hT,setIntegral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h x) (hf.pos x)

lemma interval {v : E} (hv : ‖v‖ = 1) {t : ℝ} (ht : 0 < t) (b : ℝ) :
    (stdGaussian E).real {x | |b+⟪v,x⟫| ≤ t} ≤ 2*t := by
  have he := gaussian_projection v
  rw [hv,one_pow,Real.toNNReal_one] at he
  have hm : MeasurableSet {s : ℝ | |b+s| < 2*t} :=
    measurableSet_lt (by fun_prop) measurable_const
  have h := GaussianFacts.small_ball 1 one_ne_zero b (2*t) (by positivity)
  rw [←he,measureReal_def,Measure.map_apply (by fun_prop) hm] at h
  have hs : {x | |b+⟪v,x⟫| ≤ t} ⊆ (fun x => ⟪v,x⟫) ⁻¹' {s | |b+s| < 2*t} :=
    fun _ hx => lt_of_le_of_lt hx (show t < 2*t by linarith)
  refine (measureReal_mono (μ:=stdGaussian E) hs).trans (h.trans ?_)
  norm_num
  linarith

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
lemma mask {f : E → ℝ} (hf : Light f) {S : Set E} (hs : MeasurableSet S) :
    Light (S.indicator f) := by
  obtain ⟨C,h⟩ := hf.bound
  refine ⟨hf.meas.indicator hs, Set.indicator_nonneg (fun x _ => hf.pos x),
    max C 0, fun x => ?_⟩
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
    exact le_max_of_le_left (h _)
  rw [Set.indicator_of_notMem hx]
  exact le_max_right _ _

end LongTails.Proofs.PowerMarginPanel
