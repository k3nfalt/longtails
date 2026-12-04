import LongTails.Proofs.SeparableLogisticNormalization

namespace LongTails.Proofs.SeparableLogisticFirstFaceSeparator

open LongTails.Setups.SeparableLogisticLossGD
open scoped RealInnerProductSpace

lemma exact_margin {p : Params} (D : Instance p) (hp : 0<p.γ) :
    ∃ u : Point p, ‖u‖=1 ∧ ∀ i,p.γ≤⟪u,signed D.val i⟫ := by
  classical
  obtain ⟨v,hv,_⟩ := SeparableLogisticComparator.exists_separator D hp
  let F (w : Point p) := Finset.univ.inf' Finset.univ_nonempty (fun i=>⟪w,signed D.val i⟫)
  have cont : Continuous F := Continuous.finset_inf'_apply Finset.univ_nonempty
    (fun i _ => continuous_id.inner continuous_const)
  have sv : v∈Metric.sphere (0:Point p) 1 := by simpa using hv
  obtain ⟨u,hu,hm⟩ := (isCompact_sphere (0:Point p) 1).exists_isMaxOn ⟨v,sv⟩ cont.continuousOn
  let : Nonempty {w : Point p // ‖w‖=1} := ⟨⟨v,hv⟩⟩
  have price : margin D.val ≤ F u := by
    apply ciSup_le
    intro w
    apply le_trans _ (hm (show w.val ∈ Metric.sphere (0:Point p) 1 by simpa using w.property))
    apply Finset.le_inf'
    intro i _
    exact ciInf_le (Finite.bddBelow_range _) i
  refine ⟨u,by simpa using hu,fun i=>?_⟩
  exact D.property.1.ge.trans (price.trans (Finset.inf'_le _ (Finset.mem_univ i)))

end LongTails.Proofs.SeparableLogisticFirstFaceSeparator
