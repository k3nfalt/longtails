import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic

noncomputable section

open MeasureTheory Set

namespace LongTails.Proofs.SignedQuadrature

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def weights (n : ℕ) : Set (Fin n → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

instance (n : ℕ) : CompactSpace (weights n) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).of_isClosed_subset
  · change IsClosed (Ici (0 : Fin n → ℝ) ∩ {w | ∑ i, w i = 1})
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) continuous_const)
  · intro w hw
    exact ⟨hw.1, fun i => (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
      (Finset.mem_univ i)).trans_eq hw.2⟩

def blend (s : Set E) (n : ℕ) (p : (Fin n → s) × weights n) : E :=
  ∑ i, p.2.val i • (p.1 i).val

lemma closed_hull {s : Set E} (hs : IsCompact s) : IsClosed (convexHull ℝ s) := by
  classical
  let : CompactSpace s := isCompact_iff_compactSpace.mp hs
  let I := Finset.range (Module.finrank ℝ E + 2)
  have he : convexHull ℝ s = ⋃ n ∈ I, Set.range (blend s n) := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop]
    constructor
    · intro hx
      obtain ⟨ι,fi,z,w,hz,hi,hw,h1,h2⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      have hn : Fintype.card ι ≤ Module.finrank ℝ E + 1 :=
        hi.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) _)
      refine ⟨Fintype.card ι, Finset.mem_range.mpr (by omega),
        ⟨fun i => ⟨z (e i), hz (Set.mem_range_self _)⟩,
          ⟨fun i => w (e i), fun i => (hw _).le, (e.sum_comp w).trans h1⟩⟩, ?_⟩
      exact (e.sum_comp (fun i => w i • z i)).trans h2
    · rintro ⟨n,_,p,rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => p.2.property.1 i) p.2.property.2
        (fun i _ => subset_convexHull ℝ s (p.1 i).property)
  rw [he]
  apply IsCompact.isClosed
  apply Finset.isCompact_biUnion
  intro n _
  apply isCompact_range
  unfold blend
  refine continuous_finsetSum _ (fun i _ => Continuous.smul ?_ ?_)
  · exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  · exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)

lemma average_in {a b : ℝ} (hab : a < b) (f : ℝ → E) (hc : ContinuousOn f (Icc a b)) :
    (⨍ x in Ioc a b, f x) ∈ convexHull ℝ (f '' Icc a b) := by
  refine (convex_convexHull _ _).set_average_mem
    (closed_hull (isCompact_Icc.image_of_continuousOn hc)) ?_ ?_ ?_ ?_
  · rw [Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne'
  · exact measure_Ioc_lt_top.ne
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact subset_convexHull ℝ _ ⟨x, Ioc_subset_Icc_self hx, rfl⟩
  · exact (hc.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

end LongTails.Proofs.SignedQuadrature
