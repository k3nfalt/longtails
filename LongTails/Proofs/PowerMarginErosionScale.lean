import LongTails.Proofs.PowerMarginErosionSlice

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {r : ℝ}

lemma scalar (hr : r ∈ Set.Ioc (0:ℝ) 1) {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) (hp : ∀ x, 0 ≤ f x) :
    r*(∫ x, f (r*x) ∂gaussianReal 0 1) ≤ ∫ x, f x ∂gaussianReal 0 1 := by
  simp_rw [integral_gaussianReal_eq_integral_smul (show (1 : NNReal) ≠ 0 by norm_num),
    smul_eq_mul]
  have h := Measure.integral_comp_inv_smul_of_nonneg volume
    (fun x : ℝ => gaussianPDFReal 0 1 x * f (r*x)) hr.1.le
  simp only [finrank_self,pow_one,smul_eq_mul,mul_inv_cancel_left₀ hr.1.ne'] at h
  rw [←h]
  refine integral_mono_of_nonneg (ae_of_all _ fun x =>
    mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hp x))
    ((integrable_gaussian_iff _ _ one_ne_zero _).mp hf) (ae_of_all _ fun x => ?_)
  apply mul_le_mul_of_nonneg_right _ (hp x)
  simp only [gaussianPDFReal_def,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_pow]
  apply neg_le_neg
  exact le_mul_of_one_le_left (sq_nonneg x)
    (one_le_pow₀ (one_le_inv₀ hr.1 |>.mpr hr.2))

structure Light {Ω : Type} [MeasurableSpace Ω] (f : Ω → ℝ) : Prop where
  meas : Measurable f
  pos : ∀ x, 0 ≤ f x
  bound : ∃ C, ∀ x, f x ≤ C

lemma Light.comp {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : Ω → ℝ} {g : Ω' → Ω} (hf : Light f) (hg : Measurable g) :
    Light (fun x => f (g x)) := by
  obtain ⟨C,h⟩ := hf.bound
  exact ⟨hf.meas.comp hg,fun x => hf.pos _,C,fun x => h _⟩

lemma Light.integrable {Ω : Type} [MeasurableSpace Ω] {f : Ω → ℝ} (hf : Light f)
    {μ : Measure Ω} [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨C,h⟩ := hf.bound
  refine Integrable.of_bound hf.meas.aestronglyMeasurable C (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (hf.pos x)]
  exact h x

lemma shrink {f : E → ℝ} (hf : Light f) {v : E} (hv : ‖v‖ = 1)
    (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    r * (∫ x, f (x + ((r-1)*⟪v,x⟫) • v) ∂stdGaussian E) ≤ ∫ x, f x ∂stdGaussian E := by
  let g (x : E) := f (x + ((r-1)*⟪v,x⟫) • v)
  have hg : Light g := hf.comp (by fun_prop)
  have aux {w : E → ℝ} (hw : Light w) :
      Integrable (fun x => ∫ y, w (redraw v (x,y)) ∂stdGaussian E) (stdGaussian E) ∧
      (∫ x, ∫ y, w (redraw v (x,y)) ∂stdGaussian E ∂stdGaussian E) =
        ∫ x, w x ∂stdGaussian E := by
    have hi : Integrable (fun p => w (redraw v p)) ((stdGaussian E).prod (stdGaussian E)) :=
      (hw.comp (by unfold redraw; fun_prop)).integrable
    rw [← integral_prod _ hi,←integral_map (by unfold redraw; fun_prop) hw.meas.aestronglyMeasurable,
      redraw_map v hv]
    exact ⟨hi.integral_prod_left,rfl⟩
  change r*(∫ x, g x ∂stdGaussian E) ≤ _
  rw [←(aux hg).2,←(aux hf).2,←integral_const_mul]
  apply integral_mono ((aux hg).1.const_mul r) (aux hf).1
  intro x
  let F (t : ℝ) := f (x + (t-⟪v,x⟫) • v)
  have hF : Light F := hf.comp (by fun_prop)
  have he (y : E) : g (redraw v (x,y)) = F (r*⟪v,y⟫) := by
    unfold g F
    rw [redraw_inner hv]
    congr 1
    unfold redraw
    rw [add_assoc,←add_smul]
    congr 2
    ring
  have h := scalar hr hF.integrable hF.pos
  have hmap := gaussian_projection v
  rw [hv,one_pow,Real.toNNReal_one] at hmap
  rw [←hmap,integral_map (by fun_prop) (show Measurable (fun x : ℝ => F (r*x)) from
    hF.meas.comp (by fun_prop : Measurable (fun x : ℝ => r*x))).aestronglyMeasurable,
    integral_map (by fun_prop) hF.meas.aestronglyMeasurable] at h
  simp_rw [he]
  exact h

lemma scaling {f : E → ℝ} (hf : Light f) (hr : r ∈ Set.Ioc (0:ℝ) 1) :
    r ^ finrank ℝ E * (∫ x, f (r • x) ∂stdGaussian E) ≤ ∫ x, f x ∂stdGaussian E := by
  let b := stdOrthonormalBasis ℝ E
  let g (S : Finset (Fin (finrank ℝ E))) (x : E) :=
    x + (r-1) • ∑ i ∈ S, ⟪b i,x⟫ • b i
  have h (S : Finset (Fin (finrank ℝ E))) :
      r ^ S.card * (∫ x, f (g S x) ∂stdGaussian E) ≤ ∫ x, f x ∂stdGaussian E := by
    induction S using Finset.induction_on with
    | empty => simp [g]
    | @insert i S hi ih =>
      have he (x : E) : g (insert i S) x =
          g S (x + ((r-1)*⟪b i,x⟫) • b i) := by
        have ha (j) (hj : j ∈ S) : ⟪b j,x + ((r-1)*⟪b i,x⟫) • b i⟫ • b j = ⟪b j,x⟫ • b j := by
          rw [inner_add_right,real_inner_smul_right,b.orthonormal.inner_eq_zero
            (show j ≠ i by rintro rfl; contradiction), mul_zero,add_zero]
        unfold g
        rw [sum_insert hi,smul_add,smul_smul,←add_assoc,sum_congr rfl ha]
      simp_rw [he]
      rw [card_insert_of_notMem hi,pow_succ,mul_assoc]
      have hl : Light (fun x => f (g S x)) := hf.comp (by unfold g; fun_prop)
      exact (mul_le_mul_of_nonneg_left (shrink hl (b.orthonormal.1 i) hr)
        (pow_nonneg hr.1.le _)).trans ih
  have he (x : E) : g univ x = r • x := by
    have hb := b.sum_repr x
    simp_rw [b.repr_apply_apply] at hb
    unfold g
    rw [hb,sub_smul,one_smul,add_sub_cancel]
  simpa only [he,card_univ,Fintype.card_fin] using h univ

end LongTails.Proofs.PowerMarginErosion
