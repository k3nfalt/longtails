import Mathlib.Analysis.Convex.Radon
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

namespace LongTails.Proofs.BatchedOrderCenterpoint

open Finset Set Module
open scoped Classical

lemma exists_center {E : Type*} [DecidableEq E] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (s : Finset E) (hs : s.Nonempty) :
    ∃ x : E, ∀ t : Finset E, t ⊆ s →
      (s \ t).card ≤ (s.card - 1) / (finrank ℝ E + 1) →
      x ∈ convexHull ℝ (t : Set E) := by
  classical
  let k := (s.card - 1) / (finrank ℝ E + 1)
  let family := s.powerset.filter (fun t => (s \ t).card ≤ k)
  obtain ⟨x, hx⟩ : (⋂ t ∈ family, convexHull ℝ (t : Set E)).Nonempty := by
    apply Convex.helly_theorem' (s := family) (F := fun t : Finset E => convexHull ℝ (t : Set E)) (fun t _ => convex_convexHull ℝ (t : Set E))
    intro I hI hcard
    let U := I.biUnion (fun t => s \ t)
    have hU : U.card ≤ I.card * k := Finset.card_biUnion_le_card_mul _ _ _ (fun t ht =>
      (Finset.mem_filter.mp (hI ht)).2)
    have hsmall : U.card < s.card := by
      have h1 := Nat.mul_le_mul_right k hcard
      have h2 := Nat.div_mul_le_self (s.card - 1) (finrank ℝ E + 1)
      rw [Nat.mul_comm (finrank ℝ E + 1) k] at h1
      have hn := Finset.card_pos.mpr hs
      dsimp only [k] at hU h1
      omega
    obtain ⟨v, hvs, hvU⟩ := Finset.exists_mem_notMem_of_card_lt_card hsmall
    refine ⟨v, Set.mem_iInter₂.mpr (fun t ht => subset_convexHull ℝ _ ?_)⟩
    by_contra hnot
    exact hvU (Finset.mem_biUnion.mpr ⟨t, ht, Finset.mem_sdiff.mpr ⟨hvs, hnot⟩⟩)
  exact ⟨x, fun t ht hc => Set.mem_iInter₂.mp hx t
    (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ht, hc⟩)⟩

end LongTails.Proofs.BatchedOrderCenterpoint
