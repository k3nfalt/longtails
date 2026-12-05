import Mathlib.Tactic
noncomputable section
namespace LogisticRenewal.Simultaneous
variable {ι β:Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
def cardR (X:Type*) [Fintype X]:= (Fintype.card X:ℝ)
def gain (c:β) (w:ι→ℝ) (s:ι→β):ℝ:=∑i,if s i=c then w i else 0
lemma single (i:ι) (b:β) (x:ℝ) :
    cardR β*(∑s:ι→β,if s i=b then x else 0)=cardR (ι→β)*x:=by
  let e:=Equiv.piSplitAt i (fun _=>β)
  let f:=fun q:β×({j:ι // j≠i}→β)=>if q.1=b then x else 0
  have eq:=e.sum_comp f
  change (∑s:ι→β,if s i=b then x else 0)=_ at eq
  dsimp [cardR];rw [eq,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  dsimp only [f];rw [Finset.sum_comm];simp [mul_assoc]
lemma pair (i j:ι) (ij:j≠i) (b:β) (x:ℝ):
    (cardR β)^2*(∑s:ι→β,if s i=b ∧ s j=b then x else 0)=cardR (ι→β)*x:=by
  let e:=Equiv.piSplitAt i (fun _=>β)
  let k:{j:ι//j≠i}:=⟨j,ij⟩
  let f:=fun q:β×({j:ι // j≠i}→β)=>if q.1=b then (if q.2 k=b then x else 0) else 0
  have eq:=e.sum_comp f
  have id:(∑s:ι→β,if s i=b ∧ s j=b then x else 0)=∑q,f q:=by
    rw [←eq];apply Finset.sum_congr rfl;intro s _
    change (if s i=b ∧ s j=b then x else 0)=(if s i=b then (if s j=b then x else 0) else 0)
    by_cases si:s i=b <;> simp [si]
  unfold cardR;rw [id,Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  have one:=single k b x
  dsimp only [f];rw [Finset.sum_comm];simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  dsimp [cardR] at *;linear_combination (Fintype.card β:ℝ)*one
lemma mean (b:β) (w:ι→ℝ):cardR β*∑s:ι→β,gain b w s=cardR (ι→β)*∑i,w i:=by
  unfold gain;rw [Finset.sum_comm,Finset.mul_sum,Finset.mul_sum];exact Finset.sum_congr rfl (fun i _=>single i b (w i))
end LogisticRenewal.Simultaneous
end
