import LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf
import LongTails.Proofs.SeparableLogisticIsotonic.PeriodEuclid
namespace LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf
noncomputable section
open LogisticRenewal.Motif LogisticRenewal.Period
open scoped RealInnerProductSpace
variable {p d:ℕ→ℝ} {n:ℕ} {C:ℝ}

lemma euclidean (X:FiniteBank p d 0 (n+1) C) :
    ∃Y:FiniteBank p d 0 (n+1) C,FiniteDimensional ℝ Y.E:=by
  let x : Option (Label n) → X.E :=fun i=>i.elim X.u (fun j=>X.r j)
  obtain ⟨y,gram,_⟩:=finite_realization x
  let z(k:ℕ):=y (some (event n k))
  let P(k:ℕ):=∑i∈Finset.range k,p i • z i
  have next k:P (k+1)=P k+p k • z k:=Finset.sum_range_succ ..
  have e(k:ℕ)(hk:k<n+1): x (some (event n k))=X.r k:=by
    change X.r (min k n)=_;rw [min_eq_left (Nat.le_of_lt_succ hk)]
  have read (k i:ℕ)(hk:k≤n+1)(hi:i<n+1):⟪P k,z i⟫=⟪X.pos k,X.r i⟫:=by
    induction k with
    | zero=>simp [P,X.origin]
    | succ k ih=>
      have sm:k<n+1:=by omega
      rw [next,X.evolves k sm,Nat.zero_add,inner_add_left,inner_add_left,real_inner_smul_left,
        real_inner_smul_left,ih sm.le]
      have g:=gram (some (event n k)) (some (event n i))
      rw [e _ sm,e _ hi] at g
      rw [show ⟪z k,z i⟫=_ from g]
  let Y:FiniteBank p d 0 (n+1) C:={
    E:=EuclideanSpace ℝ (Option (Label n)),r:=z,pos:=P,u:=y none,
    origin:=by simp [P],cost:=(gram none none).trans X.cost,
    separates:=fun i hi=>by
      have g:=gram none (some (event n i));rw [e _ hi] at g;exact g.trans (X.separates i hi),
    exact_radius:=fun i hi=>by
      have g:=gram (some (event n i)) (some (event n i));rw [e _ hi] at g;exact g.trans (X.exact_radius i hi),
    contact:=fun i hi=>(read i i hi.le hi).trans (X.contact i hi),
    supports:=fun i hi t ht=>(X.supports i hi t ht).trans_eq (read t i ht hi).symm,
    evolves:=fun i _=>by simpa only [Nat.zero_add] using next i}
  exact ⟨Y,inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Option (Label n))))⟩

end
end LongTails.Proofs.SeparableLogisticIsotonic.CalendarLeaf
