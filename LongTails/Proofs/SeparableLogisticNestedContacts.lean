import LongTails.Proofs.SeparableLogisticNestedFrame

namespace LongTails.Proofs.SeparableLogisticNestedContacts

open SeparableLogisticNestedFrame
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma prices {n r : ℕ} (x : Fin n → E) {e κ : ℝ} (F : Frame x e κ r) (u : E) (kn : 0≤κ)
    (hx : ∀ i,‖x i‖≤1) (vn : ∀ j<r,‖F.v j‖≤1) (start : ∀ i,0≤⟪F.p 0-u,x i⟫) :
    let U:=fun j=>u+∑ a∈Finset.range j,F.v a
    let β:=max 0 (-⟪x F.i,x F.j⟫)
    let D:=‖u‖^2+(r:ℝ)+2+(r+2)*e+2*κ-‖U r+(x F.i+x F.j)‖^2
    let debt:=fun j=>2*⟪F.p j-U j,F.v j⟫
    0≤D ∧ β≤D ∧ 1-‖x F.i‖^2≤D ∧ 1-‖x F.j‖^2≤D ∧
      (∑ j∈Finset.range r,(1-‖F.v j‖^2)/2)≤D ∧
      (∀ j<r,(1-‖F.v j‖^2)/2+debt j≤D) ∧
      2*⟪F.p r-U r,x F.i+x F.j⟫≤D ∧
      (∀ j<r,0≤debt j ∧ ∀ i<j,F.h i*⟪F.p i,F.v j⟫≤debt j) ∧
      (∀ k,0≤⟪F.p r-U r,x k⟫ ∧ ∀ i<r,F.h i*⟪F.p i,x k⟫≤2*⟪F.p r-U r,x k⟫) := by
  intro U β D debt
  have mix (w : E) (non : ∀ i,0≤⟪w,x i⟫) j (hj : j<r) : 0≤⟪w,F.v j⟫ := by
    rw [F.mixture j hj,inner_sum];simp only [real_inner_smul_right]
    exact Finset.sum_nonneg fun a _=>mul_nonneg (F.amount j hj a) (non a)
  have order j (hj : j<r) := SeparableLogisticNestedLedger.order u F.p F.v F.h j (F.v j)
    (fun i hi=>F.advance i (hi.trans hj)) (fun i hi=>F.ratio i (hi.trans hj))
    (mix _ start j hj) (fun i hi=>mix _ (F.feasible i (hi.trans hj).le) j hj)
  have tail k := SeparableLogisticNestedLedger.order u F.p F.v F.h r (x k)
    F.advance F.ratio (start k) (fun i hi=>F.feasible i hi.le k)
  have weak : ⟪x F.i,x F.j⟫≤κ-β := by
    dsimp only [β];rcases le_total 0 (-⟪x F.i,x F.j⟫) with h|h
    · rw [max_eq_right h];linarith only [kn]
    · rw [max_eq_left h,sub_zero];exact F.weak
  have work:=SeparableLogisticNestedLedger.total u F.p F.v r (x F.i) (x F.j) F.paid F.last weak
  let dv:=fun j=>(1-‖F.v j‖^2)/2
  have non (w : E) (hs : ‖w‖≤1) : 0≤1-‖w‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hs 2]
  have an j (hj : j∈Finset.range r) : 0≤dv j := div_nonneg (non _ (vn j (Finset.mem_range.mp hj))) (by norm_num)
  have bn j (hj : j∈Finset.range r) : 0≤debt j := mul_nonneg (by norm_num) (order j (Finset.mem_range.mp hj)).1
  have terminal : 0≤2*⟪F.p r-U r,x F.i+x F.j⟫ := by
    rw [inner_add_right];exact mul_nonneg (by norm_num) (add_nonneg (tail F.i).1 (tail F.j).1)
  have dd:=Finset.sum_nonneg an
  have ff:=Finset.sum_nonneg bn
  have ii:=non _ (hx F.i)
  have jj:=non _ (hx F.j)
  have bpos : 0≤β:=le_max_left _ _
  change (∑ j∈Finset.range r,(dv j+debt j))+(1-‖x F.i‖^2)+(1-‖x F.j‖^2)+β+2*⟪F.p r-U r,x F.i+x F.j⟫≤D at work
  rw [Finset.sum_add_distrib] at work
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,tail⟩
  · linarith only [work,terminal,dd,ff,ii,jj,bpos]
  · linarith only [work,terminal,dd,ff,ii,jj]
  · linarith only [work,terminal,dd,ff,jj,bpos]
  · linarith only [work,terminal,dd,ff,ii,bpos]
  · change (∑ j∈Finset.range r,dv j)≤D
    linarith only [work,terminal,ff,ii,jj,bpos]
  · intro j hj
    have one:=Finset.single_le_sum an (Finset.mem_range.mpr hj)
    have two:=Finset.single_le_sum bn (Finset.mem_range.mpr hj)
    change dv j+debt j≤D
    linarith only [work,terminal,one,two,ii,jj,bpos]
  · linarith only [work,dd,ff,ii,jj,bpos]
  · exact fun j hj=>⟨bn j (Finset.mem_range.mpr hj),(order j hj).2⟩

lemma angles {n r : ℕ} (x : Fin n → E) {e κ : ℝ} (F : Frame x e κ r) (u : E)
    (en : 0≤e) (kn : 0≤κ) (hx : ∀ i,‖x i‖≤1) (vn : ∀ j<r,‖F.v j‖≤1)
    (start : ∀ i,0≤⟪F.p 0-u,x i⟫) :
    let U:=fun j=>u+∑ a∈Finset.range j,F.v a
    let D:=‖u‖^2+(r:ℝ)+2+(r+2)*e+2*κ-‖U r+(x F.i+x F.j)‖^2
    0≤D ∧ (∑ j∈Finset.range r,(1-‖F.v j‖^2)/2)≤D ∧
    (∀ j<r,1-‖F.v j‖^2≤2*D) ∧ 1-‖x F.i‖^2≤D ∧ 1-‖x F.j‖^2≤D ∧
    |⟪x F.i,x F.j⟫|≤D+κ ∧ (∀ j<r,∀ i<j,|⟪F.v i,F.v j⟫|≤D+e) ∧
    (∀ k,k=F.i ∨ k=F.j → ∀ j<r,|⟪F.v j,x k⟫|≤D+e) ∧
    (∀ j<r,⟪F.p 0,F.v j⟫≤D+e) ∧ (∀ k,k=F.i ∨ k=F.j → ⟪F.p 0,x k⟫≤D+e) ∧
    (∀ j<r,0<j → F.h 0*⟪F.p 0,F.v j⟫≤D) ∧
    (∀ k,k=F.i ∨ k=F.j → 0<r → F.h 0*⟪F.p 0,x k⟫≤D) := by
  intro U D
  let debt:=fun j=>2*⟪F.p j-U j,F.v j⟫
  let b:=max 0 (-⟪x F.i,x F.j⟫)
  obtain ⟨dn,bc,xi,yj,ds,part,last,cost,tail⟩:=prices x F u kn hx vn start
  change 0≤D at dn
  change b≤D at bc
  change 2*⟪F.p r-U r,x F.i+x F.j⟫≤D at last
  have vnon j (hj : j<r) : 0≤1-‖F.v j‖^2 := by nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (vn j hj) 2]
  have vv j (hj : j<r) : debt j≤D ∧ 1-‖F.v j‖^2≤2*D := by
    have pr:=part j hj
    change (1-‖F.v j‖^2)/2+debt j≤D at pr
    have nn : 0≤debt j := (cost j hj).1
    constructor <;> linarith only [pr,nn,vnon j hj]
  have paid i j (hj : j<r) : i<j → F.h i*⟪F.p i,F.v j⟫≤D := fun hi=>((cost j hj).2 i hi).trans (vv j hj).1
  have non i j (hi : i≤r) (hj : j<r) : 0≤⟪F.p i,F.v j⟫ := by
    rw [F.mixture j hj,inner_sum];simp only [real_inner_smul_right]
    exact Finset.sum_nonneg fun k _=>mul_nonneg (F.amount j hj k) (F.feasible i hi k)
  have pc i j (hij : i≤j) (hj : j<r) : ⟪F.p i,F.v j⟫≤D+e := by
    rcases lt_or_eq_of_le hij with lt|rfl
    · nlinarith only [paid i j hj lt,mul_le_mul_of_nonneg_right (F.ratio i (lt.trans hj)) (non i j (lt.trans hj).le hj),dn,en]
    · linarith only [F.paid i hj,(vv i hj).2,dn,en]
  have dot j (hj : j<r) i (hi : i<j) : |⟪F.v i,F.v j⟫|≤D+e := by
    have a:=congrArg (fun v:E=>⟪v,F.v j⟫) (F.advance i (hi.trans hj))
    simp only [inner_add_left,real_inner_smul_left] at a;try rw [inner_add_left,real_inner_smul_left] at a
    have lo:=non (i+1) j (by omega) hj
    have up:=pc (i+1) j hi hj
    have pos:=mul_nonneg (by linarith only [F.ratio i (hi.trans hj)] : 0≤F.h i) (non i j (by omega) hj)
    exact abs_le.mpr ⟨by linarith only [a,paid i j hj hi,en,lo],by linarith only [a,up,pos]⟩
  have endpoint k (hk : k=F.i ∨ k=F.j) : 2*⟪F.p r-U r,x k⟫≤D ∧ ⟪F.p r,x k⟫≤D+e := by
    have hx : 0≤⟪F.p r-U r,x F.i⟫ := (tail F.i).1
    have hy : 0≤⟪F.p r-U r,x F.j⟫ := (tail F.j).1
    have charge:=F.last
    change ⟪F.p r,x F.i+x F.j⟫≤e+b/2 at charge
    rw [inner_add_right] at last charge
    rcases hk with rfl|rfl <;> constructor <;>
      linarith only [last,charge,hx,hy,F.feasible r le_rfl F.i,F.feasible r le_rfl F.j,bc,dn]
  have cap k (hk : k=F.i ∨ k=F.j) i (hi : i<r) : F.h i*⟪F.p i,x k⟫≤D := ((tail k).2 i hi).trans (endpoint k hk).1
  have endP k (hk : k=F.i ∨ k=F.j) i (hi : i≤r) : ⟪F.p i,x k⟫≤D+e := by
    rcases lt_or_eq_of_le hi with hi|rfl
    · nlinarith only [cap k hk i hi,mul_le_mul_of_nonneg_right (F.ratio i hi) (F.feasible i hi.le k),en,dn]
    · exact (endpoint k hk).2
  refine ⟨dn,ds,fun j hj=>(vv j hj).2,xi,yj,?_,dot,?_,fun j hj=>pc 0 j (Nat.zero_le _) hj,
    fun k hk=>endP k hk 0 (Nat.zero_le _),fun j hj pos=>paid 0 j hj pos,fun k hk hr=>cap k hk 0 hr⟩
  · have lo : -⟪x F.i,x F.j⟫≤b:=le_max_right _ _
    exact abs_le.mpr ⟨by linarith only [bc,lo,kn],by linarith only [F.weak,dn]⟩
  · intro k hk j hj
    have a:=congrArg (fun v:E=>⟪v,x k⟫) (F.advance j hj)
    simp only [inner_add_left,real_inner_smul_left] at a;try rw [inner_add_left,real_inner_smul_left] at a
    have pos:=mul_nonneg (by linarith only [F.ratio j hj] : 0≤F.h j) (F.feasible j hj.le k)
    exact abs_le.mpr ⟨by linarith only [a,cap k hk j hj,F.feasible (j+1) hj k,en],
      by linarith only [a,endP k hk (j+1) hj,pos]⟩

end LongTails.Proofs.SeparableLogisticNestedContacts
