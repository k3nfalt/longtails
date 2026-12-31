import LongTails.Proofs.PowerMarginPolicy

open MeasureTheory OracleTemplate Finset Real
open scoped unitInterval RealInnerProductSpace
open LongTails.Setups.PowerMarginConvex
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPolicy

open PowerMarginPrefix PowerMarginLink PowerMarginPayout PowerMarginExecution
  DuelingTestingExecution DuelingBinaryTesting

variable {d n : ℕ} {p : Params}

variable {Ω α : Type} [MeasurableSpace Ω] [Fintype α]

omit [Fintype α] in
lemma pick [Nonempty α] (S : α → Set Ω) (h : ∀ j, MeasurableSet (S j)) (s : Finset α) :
    ∃ u : Ω → α, (∀ j, MeasurableSet {x | u x = j}) ∧
      ∀ x, (∃ j ∈ s, x ∈ S j) → x ∈ S (u x) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨j⟩ := ‹Nonempty α›
    refine ⟨fun _ => j,fun k => ?_,by simp⟩
    by_cases e : j = k <;> simp [e]
  | @insert j s hj ih =>
    obtain ⟨u,hu,hx⟩ := ih
    refine ⟨fun x => if x ∈ S j then j else u x,fun k => ?_,fun x hz => ?_⟩
    · by_cases e : j = k
      · subst k
        convert (h j).union (hu j) using 1
        ext x
        by_cases he : x ∈ S j <;> simp [he]
      convert (hu k).diff (h j) using 1
      ext x
      by_cases he : x ∈ S j <;> simp [he,e]
    dsimp only
    split
    · assumption
    next ho =>
      obtain ⟨i,hi,he⟩ := hz
      exact hx x ⟨i,(mem_insert.mp hi).resolve_left (by rintro rfl; contradiction),he⟩

lemma mixture (μ : Measure Ω) [IsProbabilityMeasure μ] (y : Ω → α) :
    ∃ w : α → ℝ, (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 ∧
      ∀ f : Ω → ℝ, Integrable f μ → Measurable f → ∀ c : α → ℝ, (∀ x, c (y x) ≤ f x) →
        ∑ j, w j*c j ≤ ∫ x, f x ∂μ := by
  classical
  have hn : (Set.univ : Set Ω).Nonempty := Set.nonempty_iff_ne_empty.mpr (by
    intro h; have he := congrArg μ h; simp at he)
  let : Nonempty Ω := ⟨hn.choose⟩
  let : Nonempty α := ⟨y (Classical.arbitrary Ω)⟩
  let D := fun j => {x | y x = j}
  let S := fun j => toMeasurable μ (D j)
  obtain ⟨u,hu,hx⟩ := pick S (fun _ => measurableSet_toMeasurable _ _) univ
  let U := fun j => {x | u x = j}
  have hs (x) : x ∈ S (u x) :=
    hx x ⟨y x,mem_univ _,subset_toMeasurable μ (D (y x)) rfl⟩
  have hi (c : α → ℝ) :
      Integrable (fun x => c (u x)) μ ∧
      (∫ x, c (u x) ∂μ) = ∑ j, μ.real (U j)*c j := by
    have he : (fun x => c (u x)) = fun x => ∑ j, (U j).indicator (fun _ => c j) x := by
      funext x
      simp [Set.indicator,U]
    have hh := fun j (_ : j ∈ univ) => (integrable_const (μ:=μ) (c j)).indicator (hu j)
    rw [he]
    refine ⟨integrable_finsetSum _ hh,?_⟩
    rw [integral_finsetSum _ hh]
    apply sum_congr rfl
    intro j _
    rw [integral_indicator (hu j),setIntegral_const,smul_eq_mul]
  refine ⟨fun j => μ.real (U j),fun _ => measureReal_nonneg,?_,?_⟩
  · simpa using (hi (fun _ => 1)).2.symm
  intro f hf hm c hc
  rw [← (hi c).2]
  apply integral_mono_ae (hi c).1 hf
  have hh (j : α) : ∀ᵐ x ∂μ, x ∈ S j → c j ≤ f x := by
    have he : μ (S j ∩ {x | f x < c j}) = 0 := by
      unfold S
      rw [Measure.measure_toMeasurable_inter_of_sFinite
        (measurableSet_lt hm measurable_const) (D j)]
      suffices D j ∩ {x | f x < c j} = ∅ by rw [this,measure_empty]
      exact Set.eq_empty_of_forall_notMem fun x h =>
        not_lt.mpr (show c j ≤ f x by rw [← show y x = j from h.1]; exact hc x) h.2
    rw [ae_iff]
    refine le_antisymm ((measure_mono ?_).trans he.le) bot_le
    exact fun x h => ⟨(not_imp.mp h).1,not_le.mp (not_imp.mp h).2⟩
  filter_upwards [ae_all_iff.mpr hh] with x h
  exact h _ (hs x)

end LongTails.Proofs.PowerMarginPolicy
