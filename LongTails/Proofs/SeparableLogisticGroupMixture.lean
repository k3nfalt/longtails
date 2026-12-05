import LongTails.Proofs.SeparableLogisticAdverseAngles

namespace LongTails.Proofs.SeparableLogisticGroupMixture

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

lemma compare (x : ι → E) (hx : ∀ i,‖x i‖≤1) (G : Finset ι) (u : ι) (ug : u∈G)
    (q : ι → ℝ) (qn : ∀ i,0≤q i) (prob : ∑ i,q i=1) (S V : E) {K : ℝ} (sn : ‖S‖≤K) (vn : ‖V‖≤1)
    (mix : ∑ i,q i • x i=V) (band : ∀ i∈G,1-1/16≤⟪S,x i⟫ ∧ ⟪S,x i⟫≤1+1/16)
    (off : ∀ i∈G.erase u,⟪V,x i⟫≤1/8) :
    let a:=∑ i∈G.erase u,q i
    let t:=∑ i∈Gᶜ,q i
    (7/8)*a≤1-‖V‖^2 ∧ ⟪S,x u⟫-⟪S,V⟫≤a/8+(K+2)*t ∧ ‖V-x u‖≤2*(a+t) := by
  intro a t
  have split (f : ι → ℝ) : (∑ i,f i)=(∑ i∈G.erase u,f i)+f u+∑ i∈Gᶜ,f i := by
    rw [Finset.sum_erase_add G f ug,Finset.sum_add_sum_compl]
  have unit := split q
  change _=a+q u+t at unit
  rw [prob] at unit
  have cost (Y : E) (n : ‖Y‖≤1) (i : ι) : ⟪Y,x i⟫≤1 :=
    (real_inner_le_norm _ _).trans (by simpa only [one_mul] using mul_le_mul n (hx i) (norm_nonneg _) zero_le_one)
  have sum (Y : E) : ⟪Y,V⟫=∑ i,q i*⟪Y,x i⟫ := by
    rw [←mix,inner_sum];simp only [real_inner_smul_right]
  have pay (Y : E) (z : ℝ) (T : Finset ι) (h : ∀ i∈T,⟪Y,x i⟫≤z) :
      (∑ i∈T,q i*⟪Y,x i⟫)≤(∑ i∈T,q i)*z := by
    rw [Finset.sum_mul];exact Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (h i hi) (qn i))
  have lower (Y : E) (z : ℝ) (T : Finset ι) (h : ∀ i∈T,z≤⟪Y,x i⟫) :
      (∑ i∈T,q i)*z≤∑ i∈T,q i*⟪Y,x i⟫ := by
    rw [Finset.sum_mul];exact Finset.sum_le_sum (fun i hi=>mul_le_mul_of_nonneg_left (h i hi) (qn i))
  have vs:=sum V
  rw [real_inner_self_eq_norm_sq,split] at vs
  have nrg : (7/8)*a≤1-‖V‖^2 := by
    nlinarith only [vs,pay V (1/8) _ off,pay V 1 (Gᶜ) (fun i _=>cost V vn i),unit,mul_le_mul_of_nonneg_left (cost V vn u) (qn u)]
  refine ⟨nrg,?_,?_⟩
  · have ss:=sum S
    rw [split] at ss
    have bd:=lower S (1-1/16) (G.erase u) (fun i hi=>(band i (Finset.mem_of_mem_erase hi)).1)
    have cold (i : ι) : -K≤⟪S,x i⟫ := by
      have v:=mul_le_mul sn (hx i) (norm_nonneg _) ((norm_nonneg S).trans sn)
      linarith only [(abs_le.mp (abs_real_inner_le_norm S (x i))).1,v]
    have fee:=lower S (-K) Gᶜ (fun i _=>cold i)
    have ap : 0≤a := Finset.sum_nonneg (fun i _=>qn i)
    have tp : 0≤t := Finset.sum_nonneg (fun i _=>qn i)
    nlinarith only [ss,bd,fee,congrArg (fun z:ℝ=>z*⟪S,x u⟫) unit,
      mul_le_mul_of_nonneg_left (band u ug).2 ap,mul_le_mul_of_nonneg_left (band u ug).2 tp,tp]
  · have v : V-x u=∑ i,q i • (x i-x u) := by
      simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,mix,prob,one_smul]
    have bound i : ‖q i • (x i-x u)‖≤q i*2 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (qn i)]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hx i,hx u])) (qn i)
    have tot (T : Finset ι) : (∑ i∈T,‖q i • (x i-x u)‖)≤(∑ i∈T,q i)*2 := by
      rw [Finset.sum_mul];exact Finset.sum_le_sum (fun i _=>bound i)
    rw [v]
    apply (norm_sum_le _ _).trans
    rw [split]
    simp only [sub_self,smul_zero,norm_zero,add_zero]
    linarith only [tot (G.erase u),tot Gᶜ]


lemma replace_all (v x : ℕ → E) (ends : E) (r : ℕ) (a t : ℕ → ℝ) {K τ : ℝ}
    (kn : 0≤K) (cold : ∀ j<r,t j≤τ) (energy : ∀ j<r,(7/8)*a j≤1-‖v j‖^2) :
    let T:=(∑ j∈Finset.range r,x j)+ends
    (∀ j<r,⟪T,x j⟫-⟪T,v j⟫≤a j/8+(K+2)*t j) →
    let V:=(∑ j∈Finset.range r,v j)+ends
    ‖T‖^2-‖V‖^2≤(2/7)*(∑ j∈Finset.range r,(1-‖v j‖^2))+2*r*(K+2)*τ := by
  intro T fee V
  have tangent:=sq_nonneg ‖T-V‖
  rw [norm_sub_sq_real] at tangent
  have cost j (hj : j∈Finset.range r) :
      2*(⟪T,x j⟫-⟪T,v j⟫)≤(2/7)*(1-‖v j‖^2)+2*(K+2)*τ := by
    have jr:=Finset.mem_range.mp hj
    nlinarith only [fee j jr,energy j jr,mul_le_mul_of_nonneg_left (cold j jr) (by linarith only [kn] : 0≤K+2)]
  have all:=Finset.sum_le_sum cost
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,←inner_sum,←inner_sum] at all
  have id : ⟪T,T⟫=⟪T,∑ j∈Finset.range r,x j⟫+⟪T,ends⟫ := inner_add_right _ _ _
  rw [real_inner_self_eq_norm_sq] at id
  have add : ⟪T,V⟫=⟪T,∑ j∈Finset.range r,v j⟫+⟪T,ends⟫ := inner_add_right _ _ _
  nlinarith only [all,id,add,tangent]

end LongTails.Proofs.SeparableLogisticGroupMixture
