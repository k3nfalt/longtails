import LongTails.Proofs.PowerMarginErosionField

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
lemma flags_le (R : Field ι E) (α : ℝ) (v x y : E) :
    R.flags (redraw v (x,y)) ⊆ (R.condition α v y).flags x := by
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  rw [off_redraw] at h
  exact mem_filter.mpr ⟨hi,lt_of_le_of_lt (min_le_left _ _) (sub_lt_iff_lt_add.mpr h)⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma beyond_le (R : Field ι E) (hα : 0 ≤ α) {v : E} (hv : ‖v‖ = 1) (x y : E) :
    R.beyond α (redraw v (x,y)) ⊆ (R.condition α v y).beyond α x := by
  intro i hi
  have h := (mem_filter.mp hi).2
  rw [off_redraw] at h
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  simp only [condition]
  linarith only [h,mul_le_mul_of_nonneg_left (off_le hv (R.a i)) (show 0 ≤ 4*α by positivity)]

omit [BorelSpace E] in
lemma Valid.g_le (h : R.Valid L α m s z) (hα : 0 ≤ α) (hp : 0 ≤ p) {v : E}
    (hv : ‖v‖ = 1) (x y : E) :
    R.g α p (redraw v (x,y)) ≤ (R.condition α v y).g α p x := by
  classical
  let A := R.condition α v y
  let w := redraw v (x,y)
  by_cases hx : w ∈ R.U
  swap
  · unfold g
    rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem (show x ∉ A.U from hx)]
  have hs : A.flags x \ R.flags w ⊆ A.beyond α x \ R.beyond α w := by
    intro i hi
    obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hi
    obtain ⟨hi,ht⟩ := mem_filter.mp h₁
    change i ∈ R.I at hi
    have hc : ⟪R.a i,w⟫ ≤ R.c i := not_lt.mp fun he => h₂ (mem_filter.mpr ⟨hi,he⟩)
    refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,
      fun he => not_lt.mpr (hc.trans (h.ceil i hi).1) (mem_filter.mp he).2⟩
    simp only [A,Field.condition] at ht ⊢
    unfold w at hc
    rw [off_redraw] at hc
    exact (min_lt_iff.mp ht).resolve_left (by linarith)
  have he := card_le_card hs
  have h₁ : (R.flags w).card ≤ (A.flags x).card := card_le_card (R.flags_le α v x y)
  have h₂ : (R.beyond α w).card ≤ (A.beyond α x).card := card_le_card (R.beyond_le hα hv x y)
  rw [card_sdiff_of_subset (R.flags_le α v x y),card_sdiff_of_subset (R.beyond_le hα hv x y)] at he
  have hh : (R.beyond α w).card + (A.flags x).card ≤
      (A.beyond α x).card + (R.flags w).card := by unfold A w at *; omega
  unfold g
  rw [Set.indicator_of_mem hx,Set.indicator_of_mem (show x ∈ A.U from hx),exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : ((R.beyond α w).card : ℝ) + (A.flags x).card ≤
      (A.beyond α x).card + (R.flags w).card := by exact_mod_cast hh
  change _ ≤ ((A.beyond α x).card : ℝ) - (A.flags x).card
  linarith only [ht]

def Price (R : Field ι E) (α p u C : ℝ) : Prop :=
  (∫ x, R.g α p x ∂stdGaussian E) ≤ C * (∫ x, R.f p x ∂stdGaussian E)^(1-u)

lemma Valid.projection (h : R.Valid L α m s z) (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hu : u ≤ 1) (hC : 0 ≤ C) {v : E} (hv : ‖v‖ = 1)
    (ih : ∀ y, (R.condition α v y).Price α p u C) (y : E) :
    slice v (R.g α p) y ≤ C * slice v (R.f p) y^(1-u) := by
  have hm : MeasurableSet (R.condition α v y).U :=
    h.meas.preimage (by unfold redraw; fun_prop)
  have hg := integral_mono (μ:=stdGaussian E)
    ((R.light_g hp α h.meas).comp (show Measurable (fun x => redraw v (x,y))
      by unfold redraw; fun_prop)).integrable
    (((R.condition α v y).light_g hp α hm).integrable) (fun x => h.g_le hα hp hv x y)
  refine hg.trans ((ih y).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (integral_nonneg (fun _ => (exp_pos _).le)) ?_ (sub_nonneg.mpr hu)) hC))
  exact integral_mono ((R.condition α v y).light_f hp).integrable
    ((R.light_f hp).comp (show Measurable (fun x => redraw v (x,y)) by unfold redraw; fun_prop)).integrable
    fun x => exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr (card_le_card (R.flags_le α v x y))) (neg_nonpos.mpr hp))

end Field
end LongTails.Proofs.PowerMarginErosion
