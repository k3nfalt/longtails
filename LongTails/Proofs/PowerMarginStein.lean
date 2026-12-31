import LongTails.Proofs.PowerMarginMatrix

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginStein

open SymmetricReverseFisherGaussian PowerMarginWindows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

noncomputable def slide (u : E) (p : E × ℝ) := p.1 + (p.2 - ⟪u,p.1⟫) • u

lemma slide_map {u : E} (hu : ‖u‖ = 1) :
    MeasurePreserving (slide u) ((stdGaussian E).prod (gaussianReal 0 1)) (stdGaussian E) := by
  have he := gaussian_projection u
  rw [hu, one_pow, Real.toNNReal_one] at he
  refine ⟨by unfold slide; fun_prop, ?_⟩
  let μ := stdGaussian E
  have hm := Measure.map_prod_map μ μ measurable_id
    (show Measurable (fun x => ⟪u,x⟫) from by fun_prop)
  rw [Measure.map_id, he] at hm
  rw [hm, Measure.map_map (by unfold slide; fun_prop) (by fun_prop)]
  exact redraw_map u hu

variable {u : E} {f : E → ℝ} {D : E → E →L[ℝ] ℝ}

lemma stein_unit (hu : ‖u‖ = 1)
    (hd : ∀ x, HasFDerivAt f (D x) x)
    (hf : Integrable f (stdGaussian E))
    (hg : Integrable (fun x => D x u) (stdGaussian E))
    (hh : Integrable (fun x => ⟪u,x⟫ * f x) (stdGaussian E)) :
    (∫ x, D x u ∂stdGaussian E) = ∫ x, ⟪u,x⟫ * f x ∂stdGaussian E := by
  have hm := slide_map hu
  have hp := (hm.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hq := (hm.integrable_comp hg.aestronglyMeasurable).mpr hg
  have hr := (hm.integrable_comp hh.aestronglyMeasurable).mpr hh
  have es (F : E → ℝ) (h : Integrable F (stdGaussian E)) :
      (∫ x, F x ∂stdGaussian E) =
        ∫ p, (F ∘ slide u) p ∂(stdGaussian E).prod (gaussianReal 0 1) := by
    have ha := h.aestronglyMeasurable
    rw [← hm.map_eq] at ha
    conv_lhs => rw [← hm.map_eq]
    exact integral_map hm.measurable.aemeasurable ha
  rw [es _ hg, es _ hh, integral_prod _ hq, integral_prod _ hr]
  apply integral_congr_ae
  filter_upwards [hp.prod_right_ae,hq.prod_right_ae,hr.prod_right_ae] with x hx hy hz
  let g := fun t => slide u (x,t)
  have hder (t : ℝ) : HasDerivAt g u t := by
    simpa only [one_smul, g, slide] using
      ((((hasDerivAt_id' t).sub_const ⟪u,x⟫).smul_const u).const_add x)
  have hi (t : ℝ) : ⟪u,slide u (x,t)⟫ = t - 0 := by
    simp [slide,inner_add_right,real_inner_smul_right,hu]
  simp only [Function.comp_apply,hi] at hz ⊢
  exact gaussian_stein 0 (f ∘ g) (fun t => D (g t) u)
    (fun t => (hd _).comp_hasDerivAt t (hder t)) hx hy hz

lemma stein (u : E)
    (hd : ∀ x, HasFDerivAt f (D x) x)
    (hf : Integrable f (stdGaussian E))
    (hg : Integrable (fun x => D x u) (stdGaussian E))
    (hh : Integrable (fun x => ⟪u,x⟫ * f x) (stdGaussian E)) :
    (∫ x, D x u ∂stdGaussian E) = ∫ x, ⟪u,x⟫ * f x ∂stdGaussian E := by
  by_cases hu : u = 0
  · simp [hu]
  have hn := norm_pos_iff.mpr hu
  have hv : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  have he := stein_unit hv hd hf
    (by simpa only [map_smul,smul_eq_mul] using hg.const_mul ‖u‖⁻¹)
    (by simpa only [real_inner_smul_left,mul_assoc] using hh.const_mul ‖u‖⁻¹)
  simp only [map_smul,smul_eq_mul,real_inner_smul_left,mul_assoc,integral_const_mul] at he
  exact mul_left_cancel₀ (inv_ne_zero hn.ne') he

end LongTails.Proofs.PowerMarginStein
