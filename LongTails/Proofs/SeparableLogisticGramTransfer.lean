import LongTails.Proofs.SeparableLogisticGroupGram

namespace LongTails.Proofs.SeparableLogisticGramTransfer

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma all_pairs (G : Finset ι) (X V : ι → E) (δ : ι → ℝ) (bound : ∀ i∈G,(∑ j∈G,|⟪V i-X i,X j⟫|)≤δ i) :
    (∑ i∈G,∑ j∈G,max 0 (-⟪X i,X j⟫))≤
      (∑ i∈G,∑ j∈G,max 0 (-⟪V i,V j⟫))+2*(∑ i∈G,δ i)+(∑ i∈G,‖V i-X i‖)^2 := by
  let d:=fun i=>V i-X i
  let C:=fun i j=>|⟪d i,X j⟫|
  have meas (i j : ι) : max 0 (-⟪X i,X j⟫)≤max 0 (-⟪V i,V j⟫)+C i j+C j i+‖d i‖*‖d j‖ := by
    have id (a) : V a=X a+d a := by dsimp only [d];abel
    have ip:=real_inner_le_norm (d i) (d j)
    have data : ⟪V i,V j⟫=⟪X i,X j⟫+⟪d i,X j⟫+⟪d j,X i⟫+⟪d i,d j⟫ := by
      calc
        _=⟪X i+d i,X j+d j⟫ := congrArg₂ (fun a b : E=>⟪a,b⟫) (id i) (id j)
        _=_ := by simp only [inner_add_left,inner_add_right,real_inner_comm (X i) (d j)];ring
    dsimp only [C]
    apply max_le
    · positivity
    · linarith only [data,le_abs_self ⟪d i,X j⟫,le_abs_self ⟪d j,X i⟫,ip,le_max_right 0 (-⟪V i,V j⟫)]
  have total:=Finset.sum_le_sum (s:=G) (fun i _=>Finset.sum_le_sum (s:=G) (fun j _=>meas i j))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul] at total
  have swap : (∑ i∈G,∑ j∈G,C j i)=(∑ i∈G,∑ j∈G,C i j) := Finset.sum_comm
  have col : (∑ i∈G,∑ j∈G,C i j)≤∑ i∈G,δ i := Finset.sum_le_sum bound
  change _≤_+_+(∑ i∈G,‖d i‖)^2
  nlinarith only [total,swap,col]

lemma triangle (V : ℕ → E) (r : ℕ) :
    (∑ i∈Finset.range r,∑ j∈Finset.range r,max 0 (-⟪V i,V j⟫))=
      2*(∑ j∈Finset.range r,∑ i∈Finset.range j,max 0 (-⟪V i,V j⟫)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ (fun j=>max 0 (-⟪_,V j⟫))]
    rw [Finset.sum_add_distrib,ih,Finset.sum_range_succ (fun j=>∑ i∈Finset.range j,max 0 (-⟪V i,V j⟫))]
    rw [real_inner_self_eq_norm_sq,max_eq_left (by nlinarith only [sq_nonneg ‖V r‖] : -‖V r‖^2≤0)]
    have eq : (∑ i∈Finset.range r,max 0 (-⟪V r,V i⟫))=(∑ i∈Finset.range r,max 0 (-⟪V i,V r⟫)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_comm]
    rw [eq];ring

end LongTails.Proofs.SeparableLogisticGramTransfer
