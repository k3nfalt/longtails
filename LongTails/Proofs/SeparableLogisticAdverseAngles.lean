import LongTails.Proofs.SeparableLogisticNestedContacts

namespace LongTails.Proofs.SeparableLogisticAdverseAngles

open SeparableLogisticNestedFrame
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma row (u z : E) (p v : ℕ → E) (h : ℕ → ℝ) (j : ℕ)
    (step : ∀ i<j,p (i+1)=h i • p i+v i) (scale : ∀ i<j,2≤h i)
    (base : 0≤⟪p 0-u,z⟫) (pos : ∀ i≤j,0≤⟪p i,z⟫) :
    ∑ i∈Finset.range j,max 0 (-⟪v i,z⟫)≤2*⟪p j-(u+∑ i∈Finset.range j,v i),z⟫ := by
  rw [SeparableLogisticNestedLedger.slack u p v h j step,inner_add_left,sum_inner]
  simp only [real_inner_smul_left]
  have term i (hi : i∈Finset.range j) : max 0 (-⟪v i,z⟫)≤2*((h i-1)*⟪p i,z⟫) := by
    have ij:=Finset.mem_range.mp hi
    have non:=pos _ (show i+1≤j from ij)
    rw [step i ij,inner_add_left,real_inner_smul_left] at non
    have price:=mul_le_mul_of_nonneg_right (scale i ij) (pos i ij.le)
    apply max_le <;> nlinarith only [non,price,pos i ij.le]
  have all:=Finset.sum_le_sum term
  rw [←Finset.mul_sum] at all
  linarith only [all,base]

lemma total {n r : ℕ} (x : Fin n → E) {e κ : ℝ} (F : Frame x e κ r) (u : E)
    (kn : 0≤κ) (start : ∀ i,0≤⟪F.p 0-u,x i⟫) :
    let U:=u+∑ j∈Finset.range r,F.v j
    let D:=‖u‖^2+(r:ℝ)+2+(r+2)*e+2*κ-‖U+(x F.i+x F.j)‖^2
    (∑ j∈Finset.range r,((1-‖F.v j‖^2)/2+∑ i∈Finset.range j,max 0 (-⟪F.v i,F.v j⟫)))+
      (∑ i∈Finset.range r,max 0 (-⟪F.v i,x F.i⟫))+(∑ i∈Finset.range r,max 0 (-⟪F.v i,x F.j⟫))+
      max 0 (-⟪x F.i,x F.j⟫)+(1-‖x F.i‖^2)+(1-‖x F.j‖^2)≤D := by
  intro U D
  let N:=fun j=>u+∑ a∈Finset.range j,F.v a
  let β:=max 0 (-⟪x F.i,x F.j⟫)
  have weak : ⟪x F.i,x F.j⟫≤κ-β := by
    dsimp only [β];rcases le_total 0 (-⟪x F.i,x F.j⟫) with h|h
    · rw [max_eq_right h];linarith only [kn]
    · rw [max_eq_left h,sub_zero];exact F.weak
  have mixed w (non : ∀ i,0≤⟪w,x i⟫) j (hj : j<r) : 0≤⟪w,F.v j⟫ := by
    rw [F.mixture j hj,inner_sum];simp only [real_inner_smul_right]
    exact Finset.sum_nonneg fun i _=>mul_nonneg (F.amount j hj i) (non i)
  have term j (hj : j∈Finset.range r) :
      (1-‖F.v j‖^2)/2+(∑ i∈Finset.range j,max 0 (-⟪F.v i,F.v j⟫))≤
      (1-‖F.v j‖^2)/2+2*⟪F.p j-N j,F.v j⟫ := by
    have lt:=Finset.mem_range.mp hj
    exact add_le_add_right (row u (F.v j) F.p F.v F.h j (fun i hi=>F.advance i (hi.trans lt)) (fun i hi=>F.ratio i (hi.trans lt))
      (mixed _ start j lt) (fun i hi=>mixed _ (F.feasible i (hi.trans lt.le)) j lt)) _
  have cost:=Finset.sum_le_sum term
  have first:=row u (x F.i) F.p F.v F.h r F.advance F.ratio (start _) (fun i hi=>F.feasible i hi _)
  have second:=row u (x F.j) F.p F.v F.h r F.advance F.ratio (start _) (fun i hi=>F.feasible i hi _)
  have main:=SeparableLogisticNestedLedger.total u F.p F.v r (x F.i) (x F.j) F.paid F.last weak
  dsimp only at main
  change _+_+_+β+2*⟪F.p r-U,x F.i+x F.j⟫≤D at main
  rw [inner_add_right] at main
  change _≤2*⟪F.p r-U,x F.i⟫ at first
  change _≤2*⟪F.p r-U,x F.j⟫ at second
  change _+_+_+β+_+_≤D
  dsimp only [N] at cost
  linarith only [cost,first,second,main]

end LongTails.Proofs.SeparableLogisticAdverseAngles
