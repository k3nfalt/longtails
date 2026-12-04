import LongTails.Proofs.SeparableLogisticGroupMeasure
import LongTails.Proofs.SeparableLogisticGramTransfer

namespace LongTails.Proofs.SeparableLogisticGroupAngles

open SeparableLogisticNestedFrame SeparableLogisticGroupSelection
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma extend (v : ℕ → E) (x y : E) (r : ℕ) :
    let V:=fun i : ℕ=>if i<r then v i else if i=r then x else y
    (∑ j∈Finset.range (r+2),∑ i∈Finset.range j,max 0 (-⟪V i,V j⟫))=
      (∑ j∈Finset.range r,∑ i∈Finset.range j,max 0 (-⟪v i,v j⟫))+
      (∑ i∈Finset.range r,max 0 (-⟪v i,x⟫))+(∑ i∈Finset.range r,max 0 (-⟪v i,y⟫))+max 0 (-⟪x,y⟫) := by
  intro V
  have on i (hi : i<r) : V i=v i := ite_eq_left hi
  have first : V r=x := by simp [V]
  have second : V (r+1)=y := by simp [V]
  have base (j) (hj : j∈Finset.range r) :
      (∑ i∈Finset.range j,max 0 (-⟪V i,V j⟫))=(∑ i∈Finset.range j,max 0 (-⟪v i,v j⟫)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [on i ((Finset.mem_range.mp hi).trans (Finset.mem_range.mp hj)),on j (Finset.mem_range.mp hj)]
  have col (z:E) : (∑ i∈Finset.range r,max 0 (-⟪V i,z⟫))=(∑ i∈Finset.range r,max 0 (-⟪v i,z⟫)) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [on i (Finset.mem_range.mp hi)]
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,first,second,col,col,Finset.sum_congr rfl base];ring

lemma physical {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ b τ : ℝ}
    (F : Frame x e κ r) (A : Family x F b) (bn : 0≤b) (bu : b≤1/1000) (bk : (A.G.card:ℝ)*b≤1/100)
    (kn : 0≤κ) (tn : 0≤τ) (vn : ∀ j<r,‖F.v j‖≤1) (tu : τ≤1/100) (cold : ∀ j<r,(∑ i∈A.Gᶜ,F.weights j i)≤τ) :
    let T:=∑ i∈A.G,x i
    let k:ℝ:=A.G.card
    let h:=(r+2)*e+2*κ+2*r*(k+2)*τ
    let P:=(r:ℝ)+2-‖T‖^2+h
    12*P+2*r*τ≤1 → (∑ i∈A.G,∑ j∈A.G,max 0 (-⟪x i,x j⟫))≤70*P+3*r*(k+2)*τ := by
  intro T k h P tiny
  let I:=Finset.range (r+2)
  let X:=fun j=>x (A.label j)
  let V:=fun j : ℕ=>if j<r then F.v j else if j=r then x F.i else x F.j
  let d:=fun j=>∑ i∈A.G.erase (A.label j),F.weights j i
  let t:=fun j=>∑ i∈A.Gᶜ,F.weights j i
  let D:=(r:ℝ)+2+(r+2)*e+2*κ-‖(∑ j∈Finset.range r,F.v j)+(x F.i+x F.j)‖^2
  obtain ⟨same,_,energy,fee,dist,measure⟩:=SeparableLogisticGroupMeasure.physical x hx F A bn bu bk vn tu cold
  have value : T=(∑ j∈Finset.range r,X j)+(x F.i+x F.j) := same
  have bill:=SeparableLogisticGroupCharge.bill x hx F kn (Nat.cast_nonneg A.G.card) vn X d t cold energy
  dsimp only at bill
  rw [←value] at bill
  obtain ⟨dn,pn,dp,off⟩:=bill fee
  change 0≤D at dn
  change 0≤P at pn
  change D≤7/3*P at dp
  change _≤6*P at off
  have sumG (f : Fin n → ℝ) : (∑ i∈A.G,f i)=∑ i∈I,f (A.label i) := by rw [A.bij,Finset.sum_image A.distinct]
  let loss:=fun i=>∑ j∈A.G,|⟪V i-X i,x j⟫|
  have Xr : V r=X r := by simp [V,X,A.ends.1]
  have Xs : V (r+1)=X (r+1) := by simp [V,X,A.ends.2]
  have charge:=SeparableLogisticGramTransfer.all_pairs I X V loss (fun i _=>by rw [←sumG (fun j=>|⟪V i-X i,x j⟫|)])
  have pure : (∑ i∈A.G,∑ j∈A.G,max 0 (-⟪x i,x j⟫))=∑ i∈I,∑ j∈I,max 0 (-⟪X i,X j⟫) := by
    rw [sumG];apply Finset.sum_congr rfl;intro i _;exact sumG _
  have cov:=(SeparableLogisticAdverseAngles.total x F (0:E) kn (fun i=>by simpa using F.feasible 0 (Nat.zero_le _) i))
  simp only [zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,Finset.sum_add_distrib] at cov
  have ok (z:E) (hz:‖z‖≤1) : 0≤1-‖z‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hz 2]
  have divs:=Finset.sum_nonneg (s:=Finset.range r) (fun j hj=>div_nonneg (ok _ (vn _ (Finset.mem_range.mp hj))) (by norm_num : (0:ℝ)≤2))
  have mixed : (∑ i∈I,∑ j∈I,max 0 (-⟪V i,V j⟫))≤2*D := by
    rw [show I=Finset.range (r+2) from rfl,SeparableLogisticGramTransfer.triangle,show (∑ j∈Finset.range (r+2),∑ i∈Finset.range j,max 0 (-⟪V i,V j⟫))=_ from extend F.v (x F.i) (x F.j) r]
    change _≤D at cov
    linarith only [cov,divs,ok _ (hx F.i),ok _ (hx F.j)]
  have rem : (∑ j∈Finset.range r,t j)≤r*τ := by
    simpa only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] using Finset.sum_le_sum (s:=Finset.range r) (fun j hj=>cold j (Finset.mem_range.mp hj))
  have normrow:=Finset.sum_le_sum (s:=Finset.range r) (fun j hj=>dist j (Finset.mem_range.mp hj))
  change (∑ j∈Finset.range r,‖F.v j-X j‖)≤∑ j∈Finset.range r,2*(d j+t j) at normrow
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at normrow
  have nsum : (∑ i∈I,‖V i-X i‖)≤12*P+2*r*τ := by
    dsimp only [I];rw [Finset.sum_range_succ,Finset.sum_range_succ,Xr,Xs];simp only [sub_self,norm_zero,add_zero]
    have eq:=Finset.sum_congr (s₁:=Finset.range r) rfl (fun j hj=>show ‖V j-X j‖=‖F.v j-X j‖ by rw [show V j=F.v j from ite_eq_left (Finset.mem_range.mp hj)])
    rw [eq];linarith only [normrow,off,rem]
  have row j (hj:j∈Finset.range r) : loss j≤4*d j+(k+2)*t j := by
    dsimp only [loss];rw [show V j=F.v j from ite_eq_left (Finset.mem_range.mp hj)];exact measure j (Finset.mem_range.mp hj)
  have pay:=Finset.sum_le_sum row
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum] at pay
  have zz : 0≤k+2 := by dsimp only [k];positivity
  have csum : (∑ i∈I,loss i)≤24*P+(k+2)*r*τ := by
    dsimp only [I];rw [Finset.sum_range_succ,Finset.sum_range_succ]
    simp only [loss,Xs,Xr,sub_self,inner_zero_left,abs_zero,Finset.sum_const_zero,add_zero]
    change (∑ j∈Finset.range r,loss j)≤_
    nlinarith only [pay,off,mul_le_mul_of_nonneg_left rem zz]
  have pos : 0≤∑ i∈I,‖V i-X i‖ := Finset.sum_nonneg fun i _=>norm_nonneg _
  have kk : 0≤k := Nat.cast_nonneg _
  rw [pure]
  nlinarith only [charge,mixed,dp,pn,csum,nsum,mul_le_mul_of_nonneg_right (nsum.trans tiny) pos,
    mul_nonneg kk (mul_nonneg (Nat.cast_nonneg r) tn)]

end LongTails.Proofs.SeparableLogisticGroupAngles
