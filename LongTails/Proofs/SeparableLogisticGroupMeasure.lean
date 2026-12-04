import LongTails.Proofs.SeparableLogisticGroupSelection
import LongTails.Proofs.SeparableLogisticGroupCharge
import LongTails.Proofs.SeparableLogisticGroupGram

namespace LongTails.Proofs.SeparableLogisticGroupMeasure

open SeparableLogisticNestedFrame SeparableLogisticGroupSelection
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma physical {n r : ℕ} (x : Fin n → E) (hx : ∀ i,‖x i‖≤1) {e κ b τ : ℝ}
    (F : Frame x e κ r) (A : Family x F b) (bn : 0≤b) (bu : b≤1/1000) (bk : (A.G.card:ℝ)*b≤1/100)
    (vn : ∀ j<r,‖F.v j‖≤1) (tu : τ≤1/100) (cold : ∀ j<r,(∑ i∈A.Gᶜ,F.weights j i)≤τ) :
    let T:=∑ i∈A.G,x i
    let z:=fun j=>∑ i∈A.G.erase (A.label j),F.weights j i
    let t:=fun j=>∑ i∈A.Gᶜ,F.weights j i
    T=(∑ j∈Finset.range r,x (A.label j))+(x F.i+x F.j) ∧
    (∀ j<r,1/2≤F.weights j (A.label j)) ∧
    (∀ j<r,7/8*z j≤1-‖F.v j‖^2) ∧
    (∀ j<r,⟪T,x (A.label j)⟫-⟪T,F.v j⟫≤z j/8+(A.G.card+2:ℝ)*t j) ∧
    (∀ j<r,‖F.v j-x (A.label j)‖≤2*(z j+t j)) ∧
    (∀ j<r,(∑ i∈A.G,|⟪F.v j-x (A.label j),x i⟫|)≤4*z j+(A.G.card+2:ℝ)*t j) := by
  intro T z t
  have inG (j) (hj : j<r+2) : A.label j∈A.G := by rw [A.bij];exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hj)
  have same : T=(∑ j∈Finset.range r,x (A.label j))+(x F.i+x F.j) := by
    dsimp only [T];rw [A.bij,Finset.sum_image A.distinct,Finset.sum_range_succ,Finset.sum_range_succ,A.ends.1,A.ends.2,add_assoc]
  have U : ‖T‖≤A.G.card := by
    apply (norm_sum_le _ _).trans
    simpa only [Finset.sum_const,nsmul_eq_mul,mul_one] using Finset.sum_le_sum (s:=A.G) (fun i _=>hx i)
  have term j (jr : j<r) :
      1/2≤F.weights j (A.label j) ∧ 7/8*z j≤1-‖F.v j‖^2 ∧
      ⟪T,x (A.label j)⟫-⟪T,F.v j⟫≤z j/8+(A.G.card+2:ℝ)*t j ∧
      ‖F.v j-x (A.label j)‖≤2*(z j+t j) ∧
      (∑ i∈A.G,|⟪F.v j-x (A.label j),x i⟫|)≤4*z j+(A.G.card+2:ℝ)*t j := by
    let u:=A.label j
    have ug : u∈A.G:=inG _ (by omega)
    have near : ‖F.v j-x u‖≤1/1000 := (A.radius _ jr).trans bu
    have off i (hi : i∈A.G.erase u) : ⟪F.v j,x i⟫≤1/8 := by
      have dot:=(abs_le.mp (A.angle u ug i (Finset.mem_of_mem_erase hi) (Ne.symm (Finset.ne_of_mem_erase hi)))).2
      have pay:=(abs_le.mp (SeparableLogisticFifthRepresentatives.perturb (F.v j) (x u) (x i) (hx i) near)).2
      linarith only [dot,pay,bu]
    obtain ⟨cost,price,dist⟩:=SeparableLogisticGroupMixture.compare x hx A.G u ug (F.weights j) (F.amount j jr) (F.unit j jr)
      T (F.v j) U (vn j jr) (F.mixture j jr).symm (SeparableLogisticGroupGram.band x hx A.G bn bk (by linarith only [bu]) A.unit A.angle) off
    have gram:=SeparableLogisticGroupGram.loss x hx A.G u ug (F.weights j) (F.amount j jr) (F.unit j jr) _ (F.mixture j jr)
      (SeparableLogisticGroupGram.column x hx A.G bn bk A.angle)
    refine ⟨?_,cost,price,dist,gram⟩
    have rad : 99/100≤‖F.v j‖ := by
      have cmp:=norm_sub_norm_le (x u) (F.v j)
      rw [norm_sub_rev] at cmp
      by_contra! no
      have small : ‖x u‖≤499/500 := by linarith only [cmp,no,near]
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) small 2,A.unit u ug,bu]
    have total : z j+F.weights j u+t j=1 := by
      dsimp only [z,t,u];rw [Finset.sum_erase_add A.G _ ug,Finset.sum_add_sum_compl,F.unit j jr]
    change 7/8*z j≤_ at cost
    have small : t j≤τ := cold j jr
    nlinarith only [cost,total,small,tu,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤99/100) rad 2]
  exact ⟨same,fun j jr=>(term j jr).1,fun j jr=>(term j jr).2.1,fun j jr=>(term j jr).2.2.1,
    fun j jr=>(term j jr).2.2.2.1,fun j jr=>(term j jr).2.2.2.2⟩

end LongTails.Proofs.SeparableLogisticGroupMeasure
