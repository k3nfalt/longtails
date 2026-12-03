import LongTails.Algorithms.BatchedOrderTournament
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

namespace LongTails.Proofs.BatchedOrderTournament

open LongTails.Algorithms.BatchedOrderTournament

lemma winner_bound {ι : Type*} [Fintype ι] [Nonempty ι] (win : ι → ι → Bool)
    (f : ι → ℝ) {τ : ℝ} (hτ : 0 ≤ τ) (hirr : ∀ i, win i i = false)
    (hcmp : ∀ i j, f i + τ < f j → win i j = true ∧ win j i = false) (j : ι) :
    f (winner win) ≤ f j + 2 * τ := by
  classical
  let i := winner win
  have hmax : (victories win j).card ≤ (victories win i).card :=
    (Classical.choose_spec (Finset.exists_max_image Finset.univ
      (fun k => (victories win k).card) Finset.univ_nonempty)).2 j (Finset.mem_univ _)
  by_contra! h
  change f j + 2 * τ < f i at h
  have hji := (hcmp j i (by linarith)).1
  have hsub : victories win i ⊆ victories win j := by
    intro k hk
    have hik : win i k = true := (Finset.mem_filter.mp hk).2
    have hki : f i ≤ f k + τ := by
      by_contra! hbad
      have hfalse := (hcmp k i hbad).2
      simp [hik] at hfalse
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcmp j k (by linarith)).1⟩
  have hstrict : victories win i ⊂ victories win j := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩
    intro heq
    have hi : i ∈ victories win j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩
    rw [← heq] at hi
    have hii := (Finset.mem_filter.mp hi).2
    simp [hirr] at hii
  exact (Nat.not_lt_of_ge hmax) (Finset.card_lt_card hstrict)

end LongTails.Proofs.BatchedOrderTournament
