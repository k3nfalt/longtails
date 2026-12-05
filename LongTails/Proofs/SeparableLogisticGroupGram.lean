import LongTails.Proofs.SeparableLogisticGroupMixture

namespace LongTails.Proofs.SeparableLogisticGroupGram

open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [DecidableEq ι]

lemma column (x : ι → E) (hx : ∀ i,‖x i‖≤1) (G : Finset ι) {b : ℝ} (bn : 0≤b)
    (small : G.card*b≤1/100) (cross : ∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤3*b) (i : ι) (ig : i∈G) :
    (∑ j∈G,|⟪x i,x j⟫|)≤2 := by
  have fee:=Finset.sum_le_sum (s:=G.erase i) (fun j hj=>cross i ig j (Finset.mem_of_mem_erase hj) (Ne.symm (Finset.ne_of_mem_erase hj)))
  simp only [Finset.sum_const,nsmul_eq_mul] at fee
  have size : ((G.erase i).card:ℝ)≤G.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset i G)
  rw [←Finset.sum_erase_add G _ ig,real_inner_self_eq_norm_sq,abs_of_nonneg (sq_nonneg _)]
  nlinarith only [fee,mul_le_mul_of_nonneg_right size bn,small,pow_le_pow_left₀ (norm_nonneg _) (hx i) 2]

lemma band (x : ι → E) (hx : ∀ i,‖x i‖≤1) (G : Finset ι) {b : ℝ} (bn : 0≤b)
    (small : G.card*b≤1/100) (bu : b≤1/100) (unit : ∀ i∈G,1-b≤‖x i‖^2)
    (cross : ∀ i∈G,∀ j∈G,i≠j → |⟪x i,x j⟫|≤3*b) (i : ι) (ig : i∈G) :
    1-1/16≤⟪∑ j∈G,x j,x i⟫ ∧ ⟪∑ j∈G,x j,x i⟫≤1+1/16 := by
  have h:=Finset.sum_le_sum (s:=G.erase i) (fun j hj=>cross j (Finset.mem_of_mem_erase hj) i ig (Finset.ne_of_mem_erase hj))
  have t:=(Finset.abs_sum_le_sum_abs ..).trans h
  simp only [Finset.sum_const,nsmul_eq_mul] at t
  have size : ((G.erase i).card:ℝ)≤G.card := by exact_mod_cast Finset.card_le_card (Finset.erase_subset i G)
  rw [sum_inner,←Finset.sum_erase_add G _ ig,real_inner_self_eq_norm_sq]
  constructor <;> nlinarith only [(abs_le.mp t).1,(abs_le.mp t).2,mul_le_mul_of_nonneg_right size bn,small,bu,unit i ig,
    pow_le_pow_left₀ (norm_nonneg _) (hx i) 2]

variable [Fintype ι]

lemma loss (x : ι → E) (hx : ∀ i,‖x i‖≤1) (G : Finset ι) (u : ι) (ug : u∈G)
    (q : ι → ℝ) (qn : ∀ i,0≤q i) (prob : ∑ i,q i=1) (v : E) (mix : v=∑ i,q i • x i)
    (band : ∀ i∈G,(∑ j∈G,|⟪x i,x j⟫|)≤2) :
    (∑ j∈G,|⟪v-x u,x j⟫|)≤4*(∑ i∈G.erase u,q i)+(G.card+2:ℝ)*(∑ i∈Gᶜ,q i) := by
  let cost:=fun i=>∑ j∈G,|⟪x i-x u,x j⟫|
  have vec : v-x u=∑ i,q i • (x i-x u) := by
    simp only [smul_sub,Finset.sum_sub_distrib,←Finset.sum_smul,←mix,prob,one_smul]
  have one (j) : |⟪v-x u,x j⟫|≤∑ i,q i*|⟪x i-x u,x j⟫| := by
    rw [vec,sum_inner];simp only [real_inner_smul_left]
    apply (Finset.abs_sum_le_sum_abs ..).trans
    simp only [abs_mul,abs_of_nonneg (qn _),le_refl]
  have total:=Finset.sum_le_sum (s:=G) (fun j _=>one j)
  rw [Finset.sum_comm] at total
  simp_rw [←Finset.mul_sum] at total
  have price (i : ι) : cost i≤(∑ j∈G,|⟪x i,x j⟫|)+2 := by
    have t:=Finset.sum_le_sum (s:=G) (fun j _=>abs_sub (⟪x i,x j⟫) (⟪x u,x j⟫))
    simp only [←inner_sub_left,Finset.sum_add_distrib] at t
    exact t.trans (add_le_add_right (band u ug) _)
  have outer (i : ι) : cost i≤G.card+2 := by
    apply (price i).trans
    have t:=Finset.sum_le_sum (s:=G) (fun j _=>(abs_real_inner_le_norm (x i) (x j)).trans (mul_le_mul (hx i) (hx j) (norm_nonneg _) zero_le_one))
    simpa only [one_mul,Finset.sum_const,nsmul_eq_mul,mul_one] using add_le_add_left t 2
  change _≤∑ i,q i*cost i at total
  have own : cost u=0 := by simp [cost]
  rw [←Finset.sum_add_sum_compl G,←Finset.sum_erase_add G (fun i=>q i*cost i) ug,own,mul_zero,add_zero] at total
  have a:=Finset.sum_le_sum (s:=G.erase u) (fun i hi=>mul_le_mul_of_nonneg_left ((price i).trans (show _+2≤4 by linarith only [band i (Finset.mem_of_mem_erase hi)])) (qn i))
  have d:=Finset.sum_le_sum (s:=Gᶜ) (fun i _=>mul_le_mul_of_nonneg_left (outer i) (qn i))
  rw [←Finset.sum_mul] at a d
  nlinarith only [total,a,d]

end LongTails.Proofs.SeparableLogisticGroupGram
