import LongTails.Proofs.PowerMarginFold
import LongTails.Proofs.PowerMarginEngage

open MeasureTheory ProbabilityTheory Real Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginBackdrop

open PowerMarginPrefix PowerMarginArray PowerMarginHash PowerMarginReport
  PowerMarginLogBook PowerMarginRegistry PowerMarginExposure PowerMarginTerrain PowerMarginValley
  PowerMarginSlots PowerMarginRequest PowerMarginResponse PowerMarginFields PowerMarginForest
  PowerMarginReserve PowerMarginSpin PowerMarginBand PowerMarginCargoPath

variable {d n : ℕ} {τ : ℝ}

open PowerMarginFieldBound PowerMarginView

namespace Grid

variable (B : Grid d)

lemma image {E V : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (J : V →ₗᵢ[ℝ] E) (S : Set V) :
    (stdGaussian E).real {x | LinearMap.adjoint J.toLinearMap x ∈ S} ≤
      (stdGaussian V).real S := by
  have h := Measure.le_map_apply (μ:=stdGaussian E)
    (LinearMap.adjoint J.toLinearMap).continuous_of_finiteDimensional.measurable.aemeasurable S
  rw [gaussian] at h
  exact ENNReal.toReal_mono (measure_ne_top _ _) h

lemma enlarge {p : Space d → ℝ} {a b : ℝ} (hp : Good p a) (h : a ≤ b) : Good p b := by
  intro x v
  obtain ⟨Q,hQ,hh⟩ := hp x v
  exact ⟨Q,hQ,fun t ht => PowerMarginBowl.relax (hh t ht) h
    (mul_le_mul_of_nonneg_right h (norm_nonneg _)) (mul_le_mul_of_nonneg_right h (sq_nonneg _))⟩

lemma combine {α : Type} {f : α → Space d → ℝ} {a c : α → ℝ}
    (hf : ∀ j, Good (f j) (a j)) (hc : ∀ j, 0 ≤ c j) (s : Finset α) :
    Good (fun z => ∑ j ∈ s, c j * f j z) (∑ j ∈ s, c j * a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero_good (F:=Space d))
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact add_good (scale_good (hf j) (hc j)) ih

lemma fields {f : B.J → B.E → Space d → ℝ} {a : B.J → ℝ} {r : ℝ}
    (ht : ∀ j, (stdGaussian B.E).real {x | ¬Good (f j x) (a j)} ≤ r)
    (ha : ∀ j, B.amp j/√d*a j ≤ 1/(256*((B.l:ℝ)+1))) :
    (stdGaussian B.E).real {x | ¬Good (fun z => ∑ j, B.amp j/√d * f j x z) (1/256)} ≤
      ((B.l:ℝ)+1)*r := by
  let S := fun j => {x | ¬Good (f j x) (a j)}
  have hh : (∑ j, B.amp j/√d*a j) ≤ 1/256 := by
    refine (sum_le_sum (fun j _ => ha j)).trans ?_
    rw [sum_const,card_univ,nsmul_eq_mul]
    simp only [J,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
    field_simp
    exact le_rfl
  refine (measureReal_mono ?_).trans ((measureReal_iUnion_fintype_le S).trans ?_)
  · intro x hx
    by_contra he
    apply hx
    apply enlarge _ hh
    refine combine (f:=fun j => f j x) (fun j => ?_)
      (fun j => div_nonneg (B.amp_pos j).le (sqrt_nonneg _)) _
    exact of_not_not fun h => he (Set.mem_iUnion.mpr ⟨j,h⟩)
  exact (sum_le_sum (fun j _ => ht j)).trans_eq (by simp [J])

end Grid

end LongTails.Proofs.PowerMarginBackdrop
