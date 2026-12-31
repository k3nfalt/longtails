import LongTails.Proofs.PowerMarginErosionDrop

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

variable [DecidableEq ι] {J : Finset ι} {h : ℝ}

noncomputable def sweep (R : Field ι E) (h : ℝ) (J : Finset ι) : Field ι E :=
  {R with c := fun i => if i ∈ J then R.c i-h*‖R.a i‖ else R.c i}

omit [InnerProductSpace ℝ E] [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma sweep_empty (R : Field ι E) (h : ℝ) : R.sweep h ∅ = R := by simp [sweep]

omit [Fintype ι] [BorelSpace E] in
lemma Valid.sweep (hr : R.Valid L α m s z) (hh : 0 ≤ h) (J : Finset ι) :
    (R.sweep h J).Valid L α m s z := by
  refine ⟨hr.meas,hr.bound,hr.hit,fun i hi => ?_⟩
  simp only [Field.sweep]
  split
  · exact ((hr.ceil i hi).move hh (norm_nonneg _)).earlier (le_add_of_nonneg_right hh)
  exact hr.ceil i hi

omit [Fintype ι] [BorelSpace E] in
lemma Valid.all (hr : R.Valid L α m s z) (hh : 0 ≤ h) :
    (R.sweep h R.I).Valid L α m s (z+h) := by
  refine ⟨hr.meas,hr.bound,hr.hit,fun i hi => ?_⟩
  change i ∈ R.I at hi
  simp only [Field.sweep,ite_eq_left hi]
  exact (hr.ceil i hi).move hh (norm_nonneg _)

omit [Fintype ι] [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
lemma sweep_mono (R : Field ι E) (hp : 0 ≤ p) (hh : 0 ≤ h) (J : Finset ι) (x : E) :
    (R.sweep h J).f p x ≤ R.f p x := by
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hp)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi,?_⟩
  simp only [sweep]
  split
  · exact (sub_le_self _ (mul_nonneg hh (norm_nonneg _))).trans_lt ht
  exact ht

omit [Fintype ι] in
lemma contract (R : Field ι E) (hp : 0 ≤ p) (hh : h ∈ Set.Icc (0:ℝ) (1/32))
    (hc : ∀ i ∈ R.I, ‖R.a i‖/16 ≤ R.c i) :
    (1-16*h*finrank ℝ E)*(∫ x, R.f p x ∂stdGaussian E) ≤
      ∫ x, (R.sweep h R.I).f p x ∂stdGaussian E := by
  let r := 1-16*h
  have hr : r ∈ Set.Ioc (0:ℝ) 1 := by
    unfold r
    constructor <;> linarith [hh.1,hh.2]
  have h₁ : 1-16*h*finrank ℝ E ≤ r^finrank ℝ E := by
    have he := one_add_mul_le_pow (show -2 ≤ -(16*h) by linarith [hh.2]) (finrank ℝ E)
    unfold r
    rw [sub_eq_add_neg 1 (16*h)]
    linarith
  have hl := R.light_f hp
  have hl' := (R.sweep h R.I).light_f hp
  refine (mul_le_mul_of_nonneg_right h₁ (integral_nonneg (f:=R.f p) hl.pos)).trans ?_
  refine le_trans ?_ (scaling hl' hr)
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hr.1.le _)
  apply integral_mono hl.integrable (hl'.comp (by fun_prop : Measurable (fun x : E => r • x))).integrable
  intro x
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hp)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨hi,ht⟩ := mem_filter.mp hi
  change i ∈ R.I at hi
  refine mem_filter.mpr ⟨hi,?_⟩
  simp only [sweep,ite_eq_left hi,real_inner_smul_right] at ht
  apply lt_of_mul_lt_mul_left _ hr.1.le
  unfold r at *
  linarith only [ht,mul_le_mul_of_nonneg_left (hc i hi) hh.1]

end Field
end LongTails.Proofs.PowerMarginErosion
