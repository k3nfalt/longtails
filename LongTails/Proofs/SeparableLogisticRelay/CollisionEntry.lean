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
lemma entry (F P : ℕ→ℝ→ℝ) {a b r : ℝ} {N : ℕ} (ab : a≤b)
    (fc : ∀ j,Continuous (F j)) (pc : ∀ j,Continuous (P j))
    (low : ∀ t≤N,F t a<r ∧ P (t+1) a≤0)
    (high : ∃ t≤N,r≤F t b)
    (edge : ∀ t≤N,∀ z∈Icc a b,(∀ j<t,F j z<r) → F t z=r → 1≤P (t+1) z) :
    ∃ t≤N,span (P (t+1)) (fun z=>z∈Icc a b ∧ ∀ j≤t,F j z≤r) := by
  classical
  let exits (j : ℕ):=∃ z∈Icc a b,r≤F j z
  obtain ⟨k,hk,hk'⟩:=high
  have exk : exits k := ⟨b,right_mem_Icc.mpr ab,hk'⟩
  have ex : ∃ j,exits j := ⟨k,exk⟩
  let t:=Nat.find ex
  have tn : t≤N := (Nat.find_min' ex exk).trans hk
  have prior (j : ℕ) (ht:j<t) (z : ℝ) (hz:z∈Icc a b) : F j z<r := by
    apply lt_of_not_ge;intro bad
    exact Nat.find_min ex ht ⟨z,hz,bad⟩
  obtain ⟨z,hz,out⟩:=Nat.find_spec ex
  obtain ⟨d,hd,eq,safe⟩:=cutoff (F t) (fc t) hz.1 (low t tn).1 out
  have full : d∈Icc a b := ⟨hd.1,hd.2.trans hz.2⟩
  refine ⟨t,tn,make_span _ (pc _) _ hd.1 (Or.inl ⟨(low t tn).2,edge t tn d full (fun j hj=>prior j hj d full) eq⟩) ?_⟩
  intro w hw
  have ww : w∈Icc a b := ⟨hw.1,hw.2.trans full.2⟩
  refine ⟨ww,?_⟩
  intro j hj;obtain h|h:=lt_or_eq_of_le hj
  · exact (prior j h w ww).le
  · simpa [h] using safe w hw
end LogisticUniformCollision
