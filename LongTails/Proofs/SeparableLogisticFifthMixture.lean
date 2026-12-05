import LongTails.Proofs.SeparableLogisticFifthFrame

namespace LongTails.Proofs.SeparableLogisticFifthMixture

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

lemma compare (x : ι → E) (hx : ∀ i,‖x i‖≤1) (G : Finset ι) (u : ι) (ug : u∈G)
    (q : ι → ℝ) (qn : ∀ i,0≤q i) (prob : ∑ i,q i=1) (S V : E) (sn : ‖S‖≤4) (vn : ‖V‖≤1)
    (mix : ∑ i,q i • x i=V) (band : ∀ i∈G,1-1/16≤⟪S,x i⟫ ∧ ⟪S,x i⟫≤1+1/16)
    (off : ∀ i∈G.erase u,⟪V,x i⟫≤1/8) :
    let a:=∑ i∈G.erase u,q i
    let t:=∑ i∈Gᶜ,q i
    (7/8)*a≤1-‖V‖^2 ∧ ⟪S,x u⟫-⟪S,V⟫≤a/8+6*t ∧ ‖V-x u‖≤2*(a+t) := by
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
    have cold (i : ι) : -(4:ℝ)≤⟪S,x i⟫ := by
      have v:=mul_le_mul sn (hx i) (norm_nonneg _) (by norm_num : (0:ℝ)≤4)
      linarith only [(abs_le.mp (abs_real_inner_le_norm S (x i))).1,v]
    have fee:=lower S (-4) Gᶜ (fun i _=>cold i)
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

lemma replace_two (V Z i j x y : E) {a b t τ : ℝ} (btol : t≤τ)
    (va : 7/8*a≤1-‖V‖^2) (zb : 7/8*b≤1-‖Z‖^2)
    (one : ⟪i+j+(x+y),i⟫-⟪i+j+(x+y),V⟫≤a/8+6*t)
    (two : ⟪i+j+(x+y),j⟫-⟪i+j+(x+y),Z⟫≤b/8+6*t) :
    4-‖V+Z+(x+y)‖^2≤4-‖i+j+(x+y)‖^2+(2/7)*((1-‖V‖^2)+(1-‖Z‖^2))+24*τ := by
  let S:=i+j+(x+y)
  let T:=V+Z+(x+y)
  have tang : 0≤‖T‖^2-2*⟪S,T⟫+‖S‖^2 := by
    have z:=sq_nonneg ‖T-S‖
    rw [norm_sub_sq_real] at z
    linarith only [z,real_inner_comm S T]
  have price : ⟪S,S⟫-⟪S,T⟫≤a/8+b/8+12*t := by
    change ⟪S,i⟫-⟪S,V⟫≤_ at one
    change ⟪S,j⟫-⟪S,Z⟫≤_ at two
    change ⟪S,i+j+(x+y)⟫-⟪S,V+Z+(x+y)⟫≤_
    simp only [inner_add_right];linarith only [one,two]
  rw [real_inner_self_eq_norm_sq] at price
  change 4-‖T‖^2≤4-‖S‖^2+_+_
  linarith only [tang,price,va,zb,btol]

end LongTails.Proofs.SeparableLogisticFifthMixture
