import LongTails.Proofs.SeparableLogisticPlanarShooting
import Mathlib.Tactic
namespace LogisticUniformCollision
open LongTails.Proofs.SeparableLogisticPlanarShooting Set
lemma cutoff (F : ℝ→ℝ) (cont : Continuous F) {a b r : ℝ} (ab : a≤b) (left : F a<r) (right : r≤F b) :
    ∃ d,d∈Icc a b ∧ F d=r ∧ ∀ x∈Icc a d,F x≤r := by
  let U:=Icc a b ∩ F ⁻¹' {r}
  have ne:U.Nonempty := by
    obtain ⟨d,hd,eq⟩:=intermediate_value_Icc ab cont.continuousOn (show r∈Icc (F a) (F b) from ⟨left.le,right⟩)
    exact ⟨d,hd,eq⟩
  have cmp : IsCompact U := isCompact_Icc.inter_right (isClosed_singleton.preimage cont)
  obtain ⟨d,hd⟩:=cmp.exists_isLeast ne
  have eq : F d=r := hd.1.2
  refine ⟨d,hd.1.1,eq,?_⟩
  intro x hx
  by_contra! bad
  obtain ⟨y,hy,ey⟩:=intermediate_value_Icc hx.1 cont.continuousOn (show r∈Icc (F a) (F x) from ⟨left.le,bad.le⟩)
  have y0 : d≤y :=hd.2 ⟨⟨hy.1,hy.2.trans (hx.2.trans hd.1.1.2)⟩,ey⟩
  have xd : x=d := le_antisymm hx.2 (y0.trans hy.2)
  exact bad.ne (xd ▸ eq.symm)
end LogisticUniformCollision
