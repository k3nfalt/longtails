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

lemma twoWords {X A B:Type*}[Fintype X][Fintype A][Fintype B][DecidableEq A][DecidableEq B]
    (f:X→A→ℕ)(h:X→B→ℕ)(C J:ℕ)(fc:∀x,(∑i,f x i)≤C)(hc:∀x,(∑i,h x i)≤J)
    (inj:∀x y,f x=f y→h x=h y→x=y):
    Fintype.card X≤(Fintype.card A+C).choose (Fintype.card A)*(Fintype.card B+J).choose (Fintype.card B):=by
  let map:=fun x=>(pack (f x) C (fc x),pack (h x) J (hc x))
  have im:Function.Injective map:=by
    intro x y eq
    apply inj x y
    · funext i;exact congrArg (fun w:((Finset.univ:Finset (Option A)).finsuppAntidiag C)=>w.val (some i)) (congrArg Prod.fst eq)
    · funext i;exact congrArg (fun w:((Finset.univ:Finset (Option B)).finsuppAntidiag J)=>w.val (some i)) (congrArg Prod.snd eq)
  have lim:=Fintype.card_le_of_injective map im
  simp only [Fintype.card_prod,Fintype.card_coe,Finset.card_finsuppAntidiag_nat_eq_choose,Finset.card_univ,Fintype.card_option] at lim
  rw [show Fintype.card A+1+C-1=Fintype.card A+C by omega,show Fintype.card B+1+J-1=Fintype.card B+J by omega] at lim
  simpa only [Nat.choose_symm_add] using lim
end
end LongTails.Proofs.SeparableLogisticIntervals
