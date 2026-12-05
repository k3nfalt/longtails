import LongTails.Proofs.SeparableLogisticFifthGeometry
import LongTails.Proofs.SeparableLogisticFifthSupport

namespace LongTails.Proofs.SeparableLogisticFifthCharges

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

lemma amount (x : ι → E) (hx : ∀ i,‖x i‖≤1) (G : Finset ι) (card : G.card=4)
    (norm : ∀ i∈G,999/1000≤‖x i‖^2) (cross : ∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤1/60)
    (a : ι → ℝ) (an : ∀ i,0≤a i) (asum : ∑ i,a i=1) (V : E) (vn : ‖V‖≤1) (vec : V=∑ i,a i • x i)
    (j : ι) (jg : j∈G) (near : ‖V-x j‖≤1/125) {τ : ℝ} (tu : τ≤1/100) (cold : (∑ i∈Gᶜ,a i)≤τ) :
    let U:=∑ i∈G,x i
    1/2≤a j ∧ ‖V-x j‖≤3*(1-‖V‖^2)+2*τ ∧
      ⟪U,x j⟫-⟪U,V⟫≤(1-‖V‖^2)/7+6*τ := by
  intro U
  have un : ‖U‖≤4 := by
    apply (norm_sum_le _ _).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,card,mul_one,Nat.cast_ofNat] using Finset.sum_le_sum (s:=G) (fun i _=>hx i)
  have small i (hi : i∈G.erase j) : ⟪V,x i⟫≤1/8 := by
    have dot:=(abs_le.mp (cross j jg i (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi)))).2
    have pay:=(abs_le.mp (SeparableLogisticFifthRepresentatives.perturb V (x j) (x i) (hx i) near)).2
    linarith only [dot,pay]
  obtain ⟨cost,price,dist⟩:=SeparableLogisticFifthMixture.compare x hx G j jg a an asum U V un vn vec.symm
    (SeparableLogisticFifthSupport.band x G card hx norm cross) small
  have non : 0≤1-‖V‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) vn 2]
  have rad : 99/100≤‖V‖ := by
    have cmp:=norm_sub_norm_le (x j) V
    rw [norm_sub_rev] at cmp
    by_contra! no
    have a : ‖x j‖≤499/500 := by linarith only [cmp,near,no]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) a 2,norm j jg]
  have total : (∑ i∈G.erase j,a i)+a j+(∑ i∈Gᶜ,a i)=1 := by
    rw [Finset.sum_erase_add G a jg,Finset.sum_add_sum_compl,asum]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [cost,total,cold,tu,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) rad 2]
  · linarith only [cost,dist,cold,non]
  · linarith only [cost,price,cold]

lemma coarse {n : ℕ} (x : Fin n → E) {e κ τ : ℝ} (F : SeparableLogisticFifthGeometry.Frame x e κ)
    (en : 0≤e) (kn : 0≤κ) (et : e≤τ) (kt : κ≤τ) (vu : ‖F.V‖≤1) (zu : ‖F.Z‖≤1)
    (hx : ∀ i,‖x i‖≤1) (k l : Fin n) :
    let U:=x k+x l+(x F.i+x F.j)
    let P:=4-‖U‖^2+32*τ
    let dv:=1-‖F.V‖^2
    let dz:=1-‖F.Z‖^2
    ⟪U,x k⟫-⟪U,F.V⟫≤dv/7+6*τ → ⟪U,x l⟫-⟪U,F.Z⟫≤dz/7+6*τ →
    0≤P ∧ dv≤3*P ∧ dz≤6*P ∧ F.h*(⟪F.W,F.Z⟫+⟪F.W,x F.i+x F.j⟫)≤3*P ∧
    (let a:=3*P+e+κ
     |⟪F.V,F.Z⟫|≤a ∧ |⟪F.V,x F.i⟫|≤a ∧ |⟪F.V,x F.j⟫|≤a ∧
       |⟪F.Z,x F.i⟫|≤a ∧ |⟪F.Z,x F.j⟫|≤a ∧ |⟪x F.i,x F.j⟫|≤a) := by
  intro U P dv dz av az
  let M:=4-‖F.V+F.Z+(x F.i+x F.j)‖^2+4*e+2*κ
  let β:=max 0 (-⟪x F.i,x F.j⟫)
  have lm : -β≤⟪x F.i,x F.j⟫ := by linarith only [le_max_right 0 (-⟪x F.i,x F.j⟫)]
  have xy : ⟪x F.i,x F.j⟫≤κ-β := by
    dsimp only [β];rcases le_total 0 (-⟪x F.i,x F.j⟫) with h|h
    · rw [max_eq_right h];linarith only [kn]
    · rw [max_eq_left h,sub_zero];exact F.weak
  have tang : M≤P+(2/7)*(dv+dz) := by
    let N:=F.V+F.Z+(x F.i+x F.j)
    have price : ⟪U,U⟫-⟪U,N⟫≤(dv+dz)/7+12*τ := by
      change ⟪U,x k+x l+(x F.i+x F.j)⟫-⟪U,F.V+F.Z+(x F.i+x F.j)⟫≤_
      simp only [inner_add_right];linarith only [av,az]
    have lower:=sq_nonneg ‖N-U‖
    rw [norm_sub_sq_real] at lower
    rw [real_inner_self_eq_norm_sq] at price
    change 4-‖N‖^2+4*e+2*κ≤4-‖U‖^2+32*τ+_
    linarith only [price,lower,et,kt,kn,real_inner_comm N U]
  have wz : 0≤⟪F.W,F.Z⟫ := by
    rw [F.bv,inner_sum];simp only [real_inner_smul_right];exact Finset.sum_nonneg fun i _=>mul_nonneg (F.bn i) (F.wn i)
  have pz : 0≤⟪F.h • F.W+F.V,F.Z⟫ := by
    rw [F.bv,inner_sum];simp only [real_inner_smul_right];exact Finset.sum_nonneg fun i _=>mul_nonneg (F.bn i) (F.pn i)
  have wt : 0≤⟪F.W,x F.i+x F.j⟫ := by rw [inner_add_right];exact add_nonneg (F.wn _) (F.wn _)
  have pt : 0≤⟪F.h • F.W+F.V,x F.i+x F.j⟫ := by rw [inner_add_right];exact add_nonneg (F.pn _) (F.pn _)
  have total:=SeparableLogisticFifthFrame.measured F.W F.V F.Z (x F.i) (x F.j) F.kp en pt F.one F.two F.last xy
  have non (v : E) (uv : ‖v‖≤1) : 0≤1-‖v‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) uv 2]
  have vpos : 0≤dv:=non _ vu
  have zpos : 0≤dz:=non _ zu
  have ip:=non _ (hx F.i)
  have jp:=non _ (hx F.j)
  have bn : 0≤β:=le_max_left _ _
  have wh:=mul_nonneg (by linarith only [F.hp] : 0≤F.h) (add_nonneg wz wt)
  have kh:=mul_nonneg (by linarith only [F.kp] : 0≤F.k) pt
  change dv+dz/2+_+_+β+_+_≤M at total
  have budget : 0≤M ∧ dv≤M ∧ dz≤2*M ∧ β≤M ∧ F.h*(⟪F.W,F.Z⟫+⟪F.W,x F.i+x F.j⟫)≤M ∧ F.k*⟪F.h • F.W+F.V,x F.i+x F.j⟫≤M ∧ dv+dz≤2*M := by
    repeat' apply And.intro
    all_goals linarith only [total,vpos,zpos,ip,jp,bn,wh,kh]
  obtain ⟨mp,vbd,zbd,bcap,wcap,kcap,sum⟩:=budget
  have mm : M≤3*P := by linarith only [tang,sum,mp]
  obtain ⟨_,_,_,_,one,two,three,four,five,six⟩:=SeparableLogisticFifthContacts.read F.W F.V F.Z (x F.i) (x F.j)
    F.hp F.kp mp en kn bn (F.wn _) (F.wn _) wz (F.pn _) (F.pn _) pz (F.qn _) (F.qn _)
    (by change dv≤2*M;linarith only [vbd,mp]) zbd bcap wcap kcap F.one F.two F.last lm F.weak
  have upper : M+e+κ≤3*P+e+κ := by linarith only [mm]
  exact ⟨by linarith only [mp,mm],vbd.trans mm,by linarith only [zbd,mm],wcap.trans mm,
    one.trans upper,two.trans upper,three.trans upper,four.trans upper,five.trans upper,six.trans upper⟩

end LongTails.Proofs.SeparableLogisticFifthCharges
