import LongTails.Proofs.SeparableLogisticRelay.CollisionEntry
import LongTails.Proofs.SeparableLogisticRelay.CollisionExit
import LongTails.Proofs.SeparableLogisticRelay.CollisionContinuous
namespace LogisticUniformCollision
open LongTails.Proofs.SeparableLogisticPlanarShooting Set
noncomputable def worst (F:ℕ→ℝ→ℝ) (n:ℕ) (e:ℝ):ℝ:=(Finset.range (n+1)).sup' (Finset.mem_range.mpr (Nat.zero_lt_succ n) |> fun q => ⟨0,q⟩) (fun j=>F j e)
lemma worst_spec (F:ℕ→ℝ→ℝ) (n:ℕ) (e:ℝ):
    (∀ j≤n,F j e≤worst F n e) ∧ ∃ j≤n,F j e=worst F n e :=by
  constructor
  · intro j le;exact Finset.le_sup' (fun j=>F j e) (Finset.mem_range.mpr (by omega))
  · obtain ⟨j,h,eq⟩:=(Finset.range (n+1)).exists_mem_eq_sup' (Finset.mem_range.mpr (Nat.zero_lt_succ n) |> fun q => ⟨0,q⟩) (fun j=>F j e)
    exact ⟨j,by simpa using h,eq.symm⟩
lemma worst_cont (F:ℕ→ℝ→ℝ) (C:∀j,Continuous (F j)) (n:ℕ):Continuous (worst F n):=by
  apply Continuous.finset_sup'_apply
  intro i _;exact C i
lemma fixed_span (F X:ℕ→ℝ→ℝ) (n:ℕ) {a b r:ℝ} (ab:a≤b)
    (FC:∀j,Continuous (F j)) (XC:Continuous (X (n+1)))
    (low:(∀j≤n,F j a<r) ∧ X (n+1) a≤0) (high:∃ j≤n,r≤F j b)
    (boundary:∀j≤n,∀z∈Icc a b,(∀i<j,F i z<r) → F j z=r → (r<F (j+1) z ∧ 1≤X (j+1) z)):
    span (X (n+1)) (fun e=>e∈Icc a b ∧ ∀ j≤n,F j e≤r) :=by
  classical
  obtain ⟨i,ile,ie⟩:=(worst_spec F n a).2
  obtain ⟨j,jle,je⟩:=high
  obtain ⟨d,hd,de,safe⟩:=cutoff (worst F n) (worst_cont F FC n) ab (ie ▸ low.1 i ile) (je.trans ((worst_spec F n b).1 j jle))
  have all (j:ℕ) (jn:j≤n):F j d≤r:=((worst_spec F n d).1 j jn).trans de.le
  obtain ⟨i,hl,eq⟩:=(worst_spec F n d).2
  let E (j:ℕ):=F j d=r
  have ex:∃i,E i:=⟨i,eq.trans de⟩
  let t:=Nat.find ex
  have tn:t≤n:=(Nat.find_min' ex (show E i from eq.trans de)).trans hl
  have before (j:ℕ) (jt:j<t):F j d<r :=lt_of_le_of_ne (all j (jt.le.trans tn)) (Nat.find_min ex jt)
  obtain ⟨back,up⟩:=boundary t tn d hd before (Nat.find_spec ex)
  have tt:t=n:=by by_contra neq;exact (all (t+1) (by omega)).not_gt back
  rw [tt] at up
  apply make_span _ XC _ hd.1 (Or.inl ⟨low.2,up⟩)
  intro e he
  refine ⟨⟨he.1,he.2.trans hd.2⟩,fun j jn=>((worst_spec F n e).1 j jn).trans (safe e he)⟩
end LogisticUniformCollision
