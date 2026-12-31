import LongTails.Proofs.PowerMarginErosionWitness

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

def Event (L α m : ℝ) (a : ι → E) (b : ι → ℝ) (x : E) :=
  ∃ (S : Finset ι) (w : ι → ℕ), m ≤ S.card ∧
    Pivots S (fun i => (w i : ℝ) • a i) ∧
    (∀ i ∉ S, ⟪a i,x⟫ ≤ b i) ∧
    (∀ i ∈ S, 1 ≤ (w i : ℝ) ∧ (w i : ℝ) ≤ exp L ∧ |⟪a i,x⟫-b i| * w i ≤ α)

variable [Fintype ι] {L α m : ℝ} {a : ι → E} {b : ι → ℝ} {v : ℝ}

omit [FiniteDimensional ℝ E] in
lemma event_meas {Ω : Type} [MeasurableSpace Ω] {X : Ω → E} (h : Measurable X) :
    MeasurableSet {x | Event L α m a b (X x)} := by
  classical
  unfold Event
  simp only [Set.ofPred_exists,Set.ofPred_and,Set.ofPred_forall]
  apply MeasurableSet.iUnion
  intro S
  apply MeasurableSet.iUnion
  intro w
  refine (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
    (MeasurableSet.inter ?_ ?_))
  · exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      measurableSet_le (by fun_prop) measurable_const
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
    (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
      (measurableSet_le (by fun_prop) measurable_const))

lemma event_bound (hL : 1 ≤ L) (hn : Fintype.card ι ≤ exp L)
    (hα : 2*α ∈ Set.Icc (exp (-L)) ((2:ℝ)^(-24:ℤ)))
    (ha : ∀ i, ‖a i‖ ≤ 1) (b : ι → ℝ) (y : E) (hv : 1/2 ≤ v) :
    (stdGaussian E).real {x | Event L α m a b (y+v • x)} ≤
      exp (2^30*((finrank ℝ E:ℝ)+1)*L*(2*α)-m/(2^20*L^2)) := by
  have h₁ : 0 < v := by linarith
  refine many_hits hL hn hα (event_meas (by fun_prop)) ha
    (b:=fun i => (b i-⟪a i,y⟫)/v) ?_
  rintro x ⟨S,w,hs,hp,ht,hw⟩
  exact ⟨S,(fun i => (w i:ℝ)),hs,fun i hi => by
      have he := ht i hi
      rw [inner_add_right,real_inner_smul_right] at he
      rw [le_div_iff₀ h₁]
      linarith only [he],
    fun i hi => by
      obtain ⟨h₂,h₃,h₄⟩ := hw i hi
      refine ⟨h₂,h₃,?_⟩
      have he : ⟪a i,x⟫-(b i-⟪a i,y⟫)/v = (⟪a i,y+v • x⟫-b i)/v := by
        rw [inner_add_right,real_inner_smul_right]
        field_simp
        ring
      rw [he,abs_div,abs_of_pos h₁,div_mul_eq_mul_div,div_le_iff₀ h₁]
      have h₅ := (exp_pos _).le.trans hα.1
      linarith only [h₄,mul_le_mul_of_nonneg_left hv h₅],
    fun J hj => by simpa using hp.bound J hj⟩

end LongTails.Proofs.PowerMarginErosion
