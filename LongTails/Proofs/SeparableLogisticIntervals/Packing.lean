import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Tactic
namespace LongTails.Proofs.SeparableLogisticIntervals
noncomputable section
variable {I:Type*}[Fintype I][DecidableEq I]

def pack (f:I→ℕ)(K:ℕ)(cap:(∑i,f i)≤K):
    (Finset.univ:Finset (Option I)).finsuppAntidiag K:=by
  let a:=Finsupp.equivFunOnFinite.symm (fun j:Option I=>j.elim (K-∑i,f i) f)
  refine ⟨a,Finset.mem_finsuppAntidiag.mpr ⟨?_,Finset.subset_univ _⟩⟩
  change (∑j:Option I,j.elim (K-∑i,f i) f)=K
  rw [Fintype.sum_option];simp [Nat.sub_add_cancel cap]

end
end LongTails.Proofs.SeparableLogisticIntervals
