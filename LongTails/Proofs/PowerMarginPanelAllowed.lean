import LongTails.Proofs.PowerMarginPanelSight

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace
open LongTails.Setups.StronglyConvexDueling (Point Ball)

namespace LongTails.Proofs.PowerMarginPanel

variable {k d : ℕ}

namespace Width

variable (w : Width) (P : Memory k d) (x : Point d)
    (B G : Grid k d) (a c L : ℝ)

noncomputable def allowed : Finset (Fin k) :=
  let J := (w.view P x B G a c).ties
  if (J.card:ℝ) ≤ L^8 then J else ∅

lemma allowed_sub : w.allowed P x B G a c L ⊆ (w.view P x B G a c).ties := by
  dsimp only [allowed]
  split
  · exact Subset.rfl
  exact empty_subset _

lemma allowed_cap : ((w.allowed P x B G a c L).card:ℝ) ≤ L^8 := by
  dsimp only [allowed]
  split
  · assumption
  simp only [card_empty,Nat.cast_zero]
  positivity

lemma allowed_obs (i : Fin k) :
    MeasurableSet {p : Grid k d × Grid k d | i ∈ w.allowed P x p.1 p.2 a c L} := by
  let h (p : Grid k d × Grid k d) := (w.view P x p.1 p.2 a c).ties
  have he : Measurable (fun p => ((h p).card:ℝ)) := by
    have hb (j : Fin k) : MeasurableSet {p | j ∈ h p} := w.view_obs _ _ _ _ _
    have ht (p) : ((h p).card:ℝ) = ∑ j, {q | j ∈ h q}.indicator (fun _ => (1:ℝ)) p := by
      classical
      simp [Set.indicator]
    simp_rw [ht]
    exact Finset.measurable_fun_sum _ fun j _ => measurable_const.indicator (hb j)
  have hs := (measurableSet_le he (show Measurable (fun _ : Grid k d × Grid k d => L^8) from measurable_const)).inter (w.view_obs P x i a c)
  convert hs using 1
  ext p
  simp only [allowed,Set.mem_ofPred_eq,Set.mem_inter_iff,h]
  split <;> rename_i ht <;> simp [ht]

noncomputable def decoder (k d : ℕ) : Decoder k d where
  find P x B G := w.allowed P x B G a c L
  known P x B G H h := by simp only [allowed,w.view_known _ _ _ h]
  obs P x i := w.allowed_obs P x a c L i
  fresh P x B G i hi :=
    lt_of_lt_of_le w.fresh (((w.view P x B G a c).mem i).mp
      (w.allowed_sub _ _ _ _ _ _ _ hi)).1

end Width

end LongTails.Proofs.PowerMarginPanel
