import LongTails.Proofs.PowerMarginErosionSweep

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

variable {h : ℝ} {i : ι}

def strip (R : Field ι E) (h : ℝ) (i : ι) :=
  {x | R.c i-h*‖R.a i‖ < ⟪R.a i,x⟫ ∧ ⟪R.a i,x⟫ ≤ R.c i}

omit [Fintype ι] [FiniteDimensional ℝ E] in
lemma strip_meas (R : Field ι E) (h : ℝ) (i : ι) : MeasurableSet (R.strip h i) :=
  (measurableSet_lt measurable_const (by fun_prop : Measurable (fun x : E => ⟪R.a i,x⟫))).inter
    (measurableSet_le (by fun_prop : Measurable (fun x : E => ⟪R.a i,x⟫)) measurable_const)

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma strip_direction (R : Field ι E) (h : ℝ) (i : ι) (hi : R.a i ≠ 0) :
    ∃ v, ‖v‖ = 1 ∧ ∀ x y, redraw v (x,y) ∈ R.strip h i ↔ y ∈ R.strip h i := by
  let v := ‖R.a i‖⁻¹ • R.a i
  have he : ‖R.a i‖ • v = R.a i := smul_inv_smul₀ (norm_ne_zero_iff.mpr hi) _
  have hv : ‖v‖ = 1 := norm_smul_inv_norm hi
  refine ⟨v,hv,fun x y => ?_⟩
  have ht : ⟪R.a i,redraw v (x,y)⟫ = ⟪R.a i,y⟫ := by
    conv_lhs => lhs; rw [←he]
    conv_rhs => lhs; rw [←he]
    conv_lhs => rw [real_inner_smul_left,redraw_inner hv]
    conv_rhs => rw [real_inner_smul_left]
  simp only [strip,Set.mem_ofPred_eq,ht]

variable [DecidableEq ι] {J : Finset ι}

omit [Fintype ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma strip_flags (hi : i ∈ R.I) (hj : i ∉ J) (hh : 0 ≤ h) (x : E) :
    (((R.sweep h (insert i J)).flags x).card:ℝ) =
      (((R.sweep h J).flags x).card:ℝ)+(R.strip h i).indicator (fun _ => (1:ℝ)) x := by
  have h₁ (j : ι) (hne : j ≠ i) :
      j ∈ (R.sweep h (insert i J)).flags x ↔ j ∈ (R.sweep h J).flags x := by
    rw [flags,flags,mem_filter,mem_filter]
    simp [sweep,hne]
  have h₂ : i ∈ (R.sweep h (insert i J)).flags x ↔ R.c i - h*‖R.a i‖ < ⟪R.a i,x⟫ := by
    rw [flags,mem_filter]
    simp [sweep,hi]
  have h₃ : i ∈ (R.sweep h J).flags x ↔ R.c i < ⟪R.a i,x⟫ := by
    rw [flags,mem_filter]
    simp [sweep,hi,hj]
  by_cases ht : x ∈ R.strip h i
  · have he : (R.sweep h (insert i J)).flags x = insert i ((R.sweep h J).flags x) := by
      ext j
      by_cases hji : j=i
      · subst j
        exact iff_of_true (h₂.mpr ht.1) (mem_insert_self _ _)
      rw [h₁ _ hji,mem_insert,or_iff_right hji]
    rw [Set.indicator_of_mem ht,he,card_insert_of_notMem (mt h₃.mp (not_lt.mpr ht.2))]
    push_cast
    rfl
  have he : (R.sweep h (insert i J)).flags x = (R.sweep h J).flags x := by
    ext j
    by_cases hji : j=i
    swap
    · exact h₁ j hji
    subst j
    rw [h₂,h₃]
    exact ⟨fun h' => not_le.mp fun ht' => ht ⟨h',ht'⟩,
      (sub_le_self _ (mul_nonneg hh (norm_nonneg _))).trans_lt⟩
  rw [Set.indicator_of_notMem ht,he,add_zero]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma strip_cost (hi : i ∈ R.I) (hj : i ∉ J) (hh : 0 ≤ h) (x : E) (α p : ℝ) :
    (R.sweep h J).f p x - (R.sweep h (insert i J)).f p x =
      (1-exp (-p))*(R.strip h i).indicator ((R.sweep h J).f p) x ∧
    (R.sweep h J).g α p x - (R.sweep h (insert i J)).g α p x =
      (1-exp (-(1000*p)))*(R.strip h i).indicator ((R.sweep h J).g α p) x := by
  have he := strip_flags hi hj hh x
  constructor
  · unfold f
    rw [he]
    by_cases ht : x ∈ R.strip h i
    · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,mul_add,mul_one,exp_add]
      ring
    rw [Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,add_zero,sub_self,mul_zero]
  by_cases hx : x ∈ R.U
  swap
  · have ha (K : Finset ι) : (R.sweep h K).g α p x = 0 :=
      Set.indicator_of_notMem hx _
    by_cases ht : x ∈ R.strip h i <;> simp [ht,ha]
  have ha (K : Finset ι) : (R.sweep h K).g α p x =
      exp (1000*p*((R.beyond α x).card - (((R.sweep h K).flags x).card : ℝ))) :=
    Set.indicator_of_mem hx _
  by_cases ht : x ∈ R.strip h i
  · rw [Set.indicator_of_mem ht,ha,ha,he,Set.indicator_of_mem ht,← sub_sub,
      mul_sub (1000*p) _ 1,mul_one,sub_eq_add_neg _ (1000*p),exp_add]
    ring
  rw [Set.indicator_of_notMem ht,ha,ha,he,Set.indicator_of_notMem ht,add_zero,sub_self,mul_zero]

end Field
end LongTails.Proofs.PowerMarginErosion
