import LongTails.Proofs.PowerMarginErosionBranch

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

lemma slab_slices {v : E} (hv : ‖v‖ = 1) {f : E → ℝ}
    (hf : Light f) {T : Set E} (hT : MeasurableSet T)
    (ht : ∀ x y : E, redraw v (x,y) ∈ T ↔ y ∈ T) :
    (∫ y in T, slice v f y ∂stdGaussian E) = ∫ x in T, f x ∂stdGaussian E := by
  have h := (slices hv (hf.meas.indicator hT) (hf.integrable.indicator hT)).2
  rw [integral_indicator hT] at h
  rw [←integral_indicator hT (f:=slice v f),←h]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y ∈ T
  · rw [Set.indicator_of_mem hy]
    unfold slice
    exact integral_congr_ae (ae_of_all _ fun x =>
      (Set.indicator_of_mem ((ht x y).mpr hy) f).symm)
  · rw [Set.indicator_of_notMem hy]
    unfold slice
    have he (x : E) : T.indicator f (redraw v (x,y)) = 0 :=
      Set.indicator_of_notMem (by rwa [ht]) f
    simp [he]

lemma affine_price {u x t : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1) (hx : 0 ≤ x) (ht : 0 < t) :
    x^(1-u)*t^u ≤ t+x := by
  have he := mul_le_mul_of_nonneg_right (share_one hu hx ht)
    (show 0 ≤ t^u by positivity)
  rw [mul_assoc,←rpow_add ht,sub_add_cancel,rpow_one,add_mul,mul_assoc,div_mul_cancel₀ _ ht.ne'] at he
  linarith only [he,mul_le_mul_of_nonneg_right hu.2 ht.le,mul_nonneg hu.1 hx]

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

lemma Valid.slab (h : R.Valid L α m s z) (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C) {v : E} (hv : ‖v‖ = 1)
    (ih : ∀ y, (R.condition α v y).Price α p u C)
    {T : Set E} (hT : MeasurableSet T) (ht : ∀ x y : E, redraw v (x,y) ∈ T ↔ y ∈ T)
    {t : ℝ} (ht' : 0 < t) :
    (∫ x in T, R.g α p x ∂stdGaussian E)*t^u ≤ C*(t+∫ x in T, R.f p x ∂stdGaussian E) := by
  have hf := R.light_f hp
  have hg := R.light_g hp α h.meas
  rw [←slab_slices hv hg hT ht,←slab_slices hv hf hT ht,←integral_mul_const]
  have hi := (slices hv hg.meas hg.integrable).1
  have hj := (slices hv hf.meas hf.integrable).1
  have hk : Integrable (fun y => t + slice v (R.f p) y) (stdGaussian E) :=
    (integrable_const t).add hj
  have hl := integral_mono (μ:=(stdGaussian E).restrict T)
    ((hi.mul_const (t^u)).integrableOn) ((hk.const_mul C).integrableOn) fun y => by
      refine (mul_le_mul_of_nonneg_right (h.projection hα hp hu.2 hC hv ih y)
        (show 0 ≤ t^u by positivity)).trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (affine_price hu (integral_nonneg fun _ => hf.pos _) ht') hC
  rw [integral_const_mul,integral_add (integrable_const _) hj.integrableOn,setIntegral_const,
    smul_eq_mul] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_of_le_one_left ht'.le ((measureReal_mono (Set.subset_univ T)).trans_eq probReal_univ)) le_rfl) hC)

lemma Valid.thin (h : R.Valid L α m s z) (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C) {v : E} (hv : ‖v‖ = 1)
    (ih : ∀ y, (R.condition α v y).Price α p u (C * exp (u/64)))
    (hc : (∫ x in tail v, R.g α p x ∂stdGaussian E) ≤ (∫ x, R.g α p x ∂stdGaussian E)/100) :
    R.Price α p u C := by
  have hf := R.light_f hp
  have hg := R.light_g hp α h.meas
  obtain ⟨hi,he⟩ := slices hv hg.meas hg.integrable
  obtain ⟨hj,hd⟩ := slices hv hf.meas hf.integrable
  unfold Price
  rw [←hd,←he]
  apply PowerMarginErosion.thin hu hC hj hi (fun y => integral_nonneg fun _ => hf.pos _)
    _ (tail_meas v) (tail_mass hv) _ (h.projection hα hp hu.2 (by positivity) hv ih)
  · rw [hd]
    exact (exp_pos _).trans_le (R.mass_f hp)
  · rwa [slices_tail hv hg.meas hg.integrable,he]

end Field
end LongTails.Proofs.PowerMarginErosion
