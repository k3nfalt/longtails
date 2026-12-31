import LongTails.Proofs.PowerMarginPanelParts

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

namespace LongTails.Proofs.PowerMarginPanel

open PowerMarginErosion

variable {Ω Ξ α : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] [Fintype α] [Nonempty α]

lemma marginal {f : Ω → Ξ → ℝ} (hf : Light (Function.uncurry f)) (μ : Measure Ξ)
    [IsProbabilityMeasure μ] : Light (fun x => ∫ y, f x y ∂μ) := by
  obtain ⟨C,hC⟩ := hf.bound
  refine ⟨hf.meas.stronglyMeasurable.integral_prod_right.measurable,fun x => integral_nonneg fun y => hf.pos (x,y),
    C,fun x => ?_⟩
  have hh : Light (f x) := hf.comp (g:=fun y => (x,y)) (by fun_prop)
  simpa using integral_mono hh.integrable (integrable_const (μ:=μ) C) (fun y => hC (x,y))

lemma average_light {f : α → Ω → ℝ} (hf : ∀ i, Light (f i)) :
    Light (fun x => 𝔼 i, f i x) := by
  simp only [Fintype.expect_eq_sum_div_card,div_eq_inv_mul]
  exact light_scale (by positivity) (light_sum hf)

omit [Nonempty α] in
lemma average_integral {f : α → Ω → ℝ} (hf : ∀ i, Light (f i)) (μ : Measure Ω)
    [IsFiniteMeasure μ] :
    (∫ x, 𝔼 i, f i x ∂μ) = 𝔼 i, ∫ x, f i x ∂μ := by
  simp only [Fintype.expect_eq_sum_div_card]
  rw [integral_div,integral_finsetSum _ fun i _ => (hf i).integrable]

end LongTails.Proofs.PowerMarginPanel
