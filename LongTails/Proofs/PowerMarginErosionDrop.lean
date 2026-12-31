import LongTails.Proofs.PowerMarginErosionBranch

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

variable [DecidableEq ι]

def drop (R : Field ι E) (i : ι) : Field ι E := {R with I := R.I.erase i}

omit [BorelSpace E] [Fintype ι] in
lemma Valid.drop (h : R.Valid L α m s z) (i : ι) :
    (R.drop i).Valid L α m s z :=
  ⟨h.meas,h.bound,h.hit,fun j hj => h.ceil j (mem_erase.mp hj).2⟩

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Fintype ι] in
lemma drop_flags (R : Field ι E) (i : ι) (x : E) :
    (R.drop i).flags x = (R.flags x).erase i := by
  ext j
  rw [flags,mem_filter,mem_erase,flags,mem_filter]
  change (j ∈ R.I.erase i ∧ _) ↔ _
  rw [mem_erase,and_assoc]
  rfl

omit [Fintype ι] in
lemma drop_f (R : Field ι E) (i : ι) (hp : 0 ≤ p) :
    (∫ x, (R.drop i).f p x ∂stdGaussian E) ≤ exp p * (∫ x, R.f p x ∂stdGaussian E) := by
  rw [←integral_const_mul]
  apply integral_mono ((R.drop i).light_f hp).integrable ((R.light_f hp).integrable.const_mul _)
  intro x
  simp only [f,drop_flags,←exp_add,exp_le_exp]
  have he : ((R.flags x).card:ℝ) ≤ ((R.flags x).erase i).card+1 := by
    exact_mod_cast (card_le_card (show R.flags x ⊆ insert i ((R.flags x).erase i)
      from fun j hj => by by_cases hij : j=i <;> simp [hij,hj])).trans (card_insert_le _ _)
  linarith only [mul_le_mul_of_nonneg_left he hp]

def bad (R : Field ι E) (i : ι) := {x | R.c i < ⟪R.a i,x⟫}

omit [DecidableEq ι] [Fintype ι] [FiniteDimensional ℝ E] in
lemma bad_meas (R : Field ι E) (i : ι) : MeasurableSet (R.bad i) :=
  measurableSet_lt measurable_const (by fun_prop)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma drop_g (R : Field ι E) {i : ι} (hi : i ∈ R.I) (α p : ℝ) (x : E) :
    (R.drop i).g α p x =
      R.g α p x + (exp (1000*p)-1) * (R.bad i).indicator (R.g α p) x := by
  have h₀ : (R.drop i).U = R.U := rfl
  have h₁ : (R.drop i).beyond α x = R.beyond α x := rfl
  by_cases hx : x ∈ R.bad i
  · rw [Set.indicator_of_mem hx]
    have ht : i ∈ R.flags x := mem_filter.mpr ⟨hi,hx⟩
    have hc : (((R.flags x).erase i).card:ℝ) + 1 = (R.flags x).card :=
      by exact_mod_cast card_erase_add_one ht
    unfold g
    rw [h₀]
    by_cases hy : x ∈ R.U
    · rw [Set.indicator_of_mem hy,Set.indicator_of_mem hy,h₁,drop_flags,eq_sub_iff_add_eq.mpr hc]
      rw [show ∀ a b : ℝ, 1000*p*(a-(b-1))=1000*p+1000*p*(a-b) by intros; ring,exp_add]
      ring
    simp [hy]
  rw [Set.indicator_of_notMem hx,mul_zero,add_zero]
  have ht : i ∉ R.flags x := fun he => hx (mem_filter.mp he).2
  unfold g
  by_cases hy : x ∈ R.U
  · rw [h₀,Set.indicator_of_mem hy,Set.indicator_of_mem hy,h₁,drop_flags,erase_eq_of_notMem ht]
  simp [h₀,hy]

lemma Valid.delete (h : R.Valid L α m s z) {i : ι} (hi : i ∈ R.I)
    (hp : p ∈ Set.Icc (0:ℝ) (1/16)) (hu : u ∈ Set.Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (ih : (R.drop i).Price α p u (C * exp p))
    (hv : (∫ x, R.g α p x ∂stdGaussian E)/100 ≤ ∫ x in R.bad i, R.g α p x ∂stdGaussian E) :
    R.Price α p u C := by
  have hf := R.light_f hp.1
  have hg := R.light_g hp.1 α h.meas
  have hd := hg.integrable.indicator (R.bad_meas i) (μ:=stdGaussian E)
  have he := ih
  unfold Price at he ⊢
  simp_rw [drop_g R hi] at he
  rw [integral_add hg.integrable (hd.const_mul _), integral_const_mul,
    integral_indicator (R.bad_meas i)] at he
  apply le_of_mul_le_mul_left _ (exp_pos (3*p))
  have h₁ := mul_le_mul_of_nonneg_right (fund hp)
    (integral_nonneg (μ:=stdGaussian E) hg.pos)
  have h₂ := mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (one_le_exp_iff.mpr
    (show 0 ≤ 1000*p by linarith [hp.1])))
  refine (show exp (3*p)*(∫ x, R.g α p x ∂stdGaussian E) ≤ _ from
    by linarith only [h₁,h₂]).trans (he.trans ?_)
  have ha := integral_nonneg (f:=R.f p) (μ:=stdGaussian E) hf.pos
  have hb := integral_nonneg (f:=(R.drop i).f p) (μ:=stdGaussian E) ((R.drop i).light_f hp.1).pos
  refine (mul_le_mul_of_nonneg_left (rpow_le_rpow hb (R.drop_f i hp.1) (sub_nonneg.mpr hu.2))
    (mul_nonneg hC (exp_pos _).le)).trans ?_
  rw [mul_rpow (exp_pos _).le ha,←exp_mul]
  have hc : exp p * exp (p*(1-u)) ≤ exp (3*p) := by
    rw [←exp_add,exp_le_exp]
    nlinarith only [hp.1,hu.1]
  linarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hC)
    (rpow_nonneg ha (1-u))]

end Field
end LongTails.Proofs.PowerMarginErosion
