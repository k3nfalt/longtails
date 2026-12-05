import LongTails.Proofs.SeparableLogisticGroupMixture

namespace LongTails.Proofs.SeparableLogisticGroupCharge

open SeparableLogisticNestedFrame
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma bill {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ τ K : ℝ} (F : Frame x e κ r)
    (kn : 0≤κ) (Kn : 0≤K) (vn : ∀ j<r,‖F.v j‖≤1) (y : ℕ → E) (a t : ℕ → ℝ)
    (cold : ∀ j<r,t j≤τ) (energy : ∀ j<r,7/8*a j≤1-‖F.v j‖^2) :
    let T:=(∑ j∈Finset.range r,y j)+(x F.i+x F.j)
    let V:=(∑ j∈Finset.range r,F.v j)+(x F.i+x F.j)
    let D:=(r:ℝ)+2+(r+2)*e+2*κ-‖V‖^2
    let P:=(r:ℝ)+2-‖T‖^2+((r+2)*e+2*κ+2*r*(K+2)*τ)
    (∀ j<r,⟪T,y j⟫-⟪T,F.v j⟫≤a j/8+(K+2)*t j) →
    0≤D ∧ 0≤P ∧ D≤7/3*P ∧ (∑ j∈Finset.range r,a j)≤6*P := by
  intro T V D P fee
  have tangent:=SeparableLogisticGroupMixture.replace_all F.v y (x F.i+x F.j) r a t Kn cold energy fee
  obtain ⟨non,_,_,_,deficit,_⟩:=SeparableLogisticNestedContacts.prices x F (0:E) kn hx vn (fun i=>by simpa using F.feasible 0 (Nat.zero_le _) i)
  simp only [zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at non deficit
  change 0≤D at non
  change _≤D at deficit
  have sum:=Finset.sum_le_sum (s:=Finset.range r) (fun j hj=>energy j (Finset.mem_range.mp hj))
  rw [←Finset.mul_sum] at sum
  rw [←Finset.sum_div] at deficit
  change ‖T‖^2-‖V‖^2≤_ at tangent
  have ident : D-P=‖T‖^2-‖V‖^2-2*r*(K+2)*τ := by dsimp only [D,P];ring
  refine ⟨non,?_,?_,?_⟩ <;> linarith only [non,deficit,tangent,ident,sum]

lemma score {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ A S : ℝ} (F : Frame x e κ r)
    (rn : 0<r) (en : 0≤e) (kn : 0≤κ) (ap : 0<A) (sp : 0≤S) (scale : A*F.h 0=S)
    (vn : ∀ j<r,‖F.v j‖≤1) (w : E) (vec : w=S • F.p 0)
    (raw : 2*⟪w,F.v 0⟫≤A*(1-‖F.v 0‖^2+e)) (f : ℕ → Fin n) (mass : ∀ j<r,1/2≤F.weights j (f j)) :
    let V:=(∑ j∈Finset.range r,F.v j)+(x F.i+x F.j)
    let D:=(r:ℝ)+2+(r+2)*e+2*κ-‖V‖^2
    let T:=(∑ j∈Finset.range r,x (f j))+(x F.i+x F.j)
    ⟪w,T⟫≤2*((r:ℝ)+2)*A*(D+e) := by
  intro V D T
  obtain ⟨dn,_,deficit,_,_,_,_,_,_,_,later,ends⟩:=SeparableLogisticNestedContacts.angles x F (0:E) en kn hx vn
    (fun i=>by simpa using F.feasible 0 (Nat.zero_le _) i)
  simp only [zero_add,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at dn deficit later ends
  change 0≤D at dn
  have z j (hj : j<r) : ⟪w,F.v j⟫≤A*(D+e) := by
    by_cases nz:j=0
    · subst j
      have d : 1-‖F.v 0‖^2≤2*D := deficit _ rn
      nlinarith only [raw,mul_le_mul_of_nonneg_left d ap.le,mul_nonneg ap.le en]
    · have h:=mul_le_mul_of_nonneg_left (later j hj (Nat.pos_of_ne_zero nz)) ap.le
      rw [←mul_assoc,scale] at h
      rw [vec,real_inner_smul_left]
      change _≤A*D at h
      nlinarith only [h,mul_nonneg ap.le en]
  have feas i : 0≤⟪w,x i⟫ := by rw [vec,real_inner_smul_left];exact mul_nonneg sp (F.feasible 0 (Nat.zero_le _) i)
  have rep j (hj : j∈Finset.range r) : ⟪w,x (f j)⟫≤2*(A*(D+e)) := by
    have jr:=Finset.mem_range.mp hj
    have h:=Finset.single_le_sum (s:=Finset.univ) (f:=fun i=>F.weights j i*⟪w,x i⟫)
      (fun i _=>mul_nonneg (F.amount j jr i) (feas i)) (Finset.mem_univ (f j))
    have p:=z j jr
    rw [F.mixture j jr,inner_sum] at p
    simp only [real_inner_smul_right] at p
    nlinarith only [p,h,mul_le_mul_of_nonneg_right (mass j jr) (feas (f j))]
  have endpoint i (hi : i=F.i ∨ i=F.j) : ⟪w,x i⟫≤A*D := by
    rw [vec,real_inner_smul_left,←scale,mul_assoc]
    exact mul_le_mul_of_nonneg_left (ends _ hi rn) ap.le
  have sum:=Finset.sum_le_sum rep
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at sum
  change ⟪w,(∑ j∈Finset.range r,x (f j))+(x F.i+x F.j)⟫≤_
  rw [inner_add_right,inner_add_right,inner_sum]
  nlinarith only [sum,endpoint _ (Or.inl rfl),endpoint _ (Or.inr rfl),mul_nonneg ap.le en,mul_nonneg ap.le dn]

end LongTails.Proofs.SeparableLogisticGroupCharge
