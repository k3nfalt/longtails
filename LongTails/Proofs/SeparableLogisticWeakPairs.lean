import LongTails.Proofs.SeparableLogisticWindowHorizon
import LongTails.Proofs.SeparableLogisticCriticalGeometry

namespace LongTails.Proofs.SeparableLogisticWeakPairs

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma acute_step (x : ι → E) {B θ m κ : ℝ} (t : ℕ) (hx : ∀ i, ‖x i‖ ≤ 1)
    (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) (hk : 0 < κ) (hk' : κ ≤ 1)
    (hsize : (Fintype.card ι:ℝ)*θ ≤ κ*m/8) (htau : 1/(B*θ) ≤ κ*m/4)
    (hfeas : ∀ i,0 ≤ ⟪point x B t,x i⟫) (h₀ : m ≤ ∑ j,weight x B t j)
    (h₁ : m ≤ ∑ j,weight x B (t+1) j)
    (hpair : ∀ i ∈ touch x B θ (t+1),∀ j ∈ touch x B θ t,κ ≤ ⟪x j,x i⟫) : False := by
  have hex : ∃ i, i ∈ touch x B θ (t+1) := by
    by_contra! hn
    have hh := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      (show weight x B (t+1) i ≤ θ from le_of_not_ge (fun h => hn i
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩)))
    rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hh
    nlinarith only [h₁,hh,hsize,hm,mul_le_mul_of_nonneg_right hk' hm.le]
  obtain ⟨i,hi⟩ := hex
  have hterms (j : ι) : κ*weight x B t j-2*θ ≤ weight x B t j*⟪x j,x i⟫ := by
    have hw : 0 ≤ weight x B t j := Real.sigmoid_nonneg _
    by_cases hj : j ∈ touch x B θ t
    · linarith only [mul_le_mul_of_nonneg_right (hpair i hi j hj) hw,hθ]
    · have hj' : weight x B t j ≤ θ := le_of_not_ge fun h =>
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have habs := (abs_le.mp (abs_real_inner_le_norm (x j) (x i))).1
      have hxy := mul_le_mul (hx j) (hx i) (norm_nonneg _) zero_le_one
      have hl : -1 ≤ ⟪x j,x i⟫ := by linarith
      nlinarith only [mul_le_mul_of_nonneg_left hl hw,mul_le_mul_of_nonneg_right hk' hw,hj']
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hterms j)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,Finset.card_univ] at hsum
  have hscore := margin_touched x hB hθ (t+1) i (Finset.mem_filter.mp hi).2
  change ⟪point x B t+∑ j,weight x B t j • x j,x i⟫ ≤ _ at hscore
  rw [inner_add_left,sum_inner] at hscore
  simp only [real_inner_smul_left] at hscore
  nlinarith only [hsum,hscore,hfeas i,hsize,htau,mul_le_mul_of_nonneg_left h₀ hk.le,mul_pos hk hm]

open LongTails.Setups.SeparableLogisticLossGD
open LongTails.Proofs.SeparableLogisticCriticalGeometry

omit [DecidableEq ι] in
lemma mean_deficit (x : ι → E) (hx : ∀ i, ‖x i‖ ≤ 1) (c : ι → ℝ)
    (hc : ∀ i,0 ≤ c i) (hs : ∑ i,c i=1) (i : ι) :
    let W := ∑ j,c j • x j
    ⟪W,x i⟫ ≤ 1/2 → ‖W‖^2 ≤ 1-c i/2 := by
  let W := ∑ j,c j • x j
  change ⟪W,x i⟫ ≤ 1/2 → ‖W‖^2 ≤ 1-c i/2
  intro hi
  have hnorm : ‖W‖ ≤ 1 := calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ j,c j := by
      apply Finset.sum_le_sum; intro j _
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hc j)]
      simpa using mul_le_mul_of_nonneg_left (hx j) (hc j)
    _ = _ := hs
  have hinner (j : ι) : ⟪W,x j⟫ ≤ 1 := by
    have h := mul_le_mul hnorm (hx j) (norm_nonneg _) zero_le_one
    exact (real_inner_le_norm _ _).trans (by simpa using h)
  have hsingle := Finset.single_le_sum (f := fun j => c j*(1-⟪W,x j⟫))
    (fun j _ => mul_nonneg (hc j) (sub_nonneg.mpr (hinner j))) (Finset.mem_univ i)
  have he : ∑ j,c j*⟪W,x j⟫=‖W‖^2 := by
    calc
      _ = ⟪W,∑ j,c j • x j⟫ := by simp [inner_sum,real_inner_smul_right]
      _ = _ := real_inner_self_eq_norm_sq _
  simp only [mul_sub,mul_one,Finset.sum_sub_distrib,hs,he] at hsingle
  linarith only [hsingle,mul_le_mul_of_nonneg_left hi (hc i)]

lemma weak_step {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ)
    {B θ U : ℝ} (hB : 0 < B) (hθ : 0 < θ) (_hU : 0 < U)
    (hg : 3-1/(16*U) ≤ 9*(p.γ/p.R)^2)
    (htau : 1/(B*θ) ≤ 1/128) (t : ℕ) (ht : 1 ≤ t)
    (hbound : total (row D.val) B t ≤ U) (hsmall : (∑ i,weight (row D.val) B t i) ≤ 1/128)
    (i j : Fin p.n) (hi : i ∈ touch (row D.val) B θ (t+1)) (hj : j ∈ touch (row D.val) B θ t) :
    1/(16*U) ≤ ⟪row D.val j,row D.val i⟫ := by
  let x := row D.val
  let S := total x B t
  let c := fun k => S⁻¹*coeff x B t k
  let W := ∑ k,c k • x k
  have hc₀ (k : Fin p.n) : 1/2 ≤ coeff x B t k := by
    have h := coeff_mono x B k ht
    simpa [coeff,weight,point] using h
  have hS : 1/2 ≤ S := (hc₀ i).trans (Finset.single_le_sum (fun k _ => coeff_nonneg x B t k) (Finset.mem_univ i))
  have hSp : 0 < S := by linarith
  have hc (k) : 0 ≤ c k := mul_nonneg (inv_pos.mpr hSp).le (coeff_nonneg _ _ _ _)
  have hs : ∑ k,c k=1 := by dsimp only [c]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hSp.ne'
  have hW : W=S⁻¹ • point x B t := by
    rw [point_eq,Finset.smul_sum]; simp [W,c,mul_smul]
  have hcurr := margin_touched x hB hθ t j (Finset.mem_filter.mp hj).2
  have hnext := margin_touched x hB hθ (t+1) i (Finset.mem_filter.mp hi).2
  have hmove := (abs_le.mp (margin_move x B (row_norm D hR) (Nat.le_succ t) i)).1
  rw [total_succ] at hmove
  have hcurri : ⟪point x B t,x i⟫ ≤ 1/64 := by linarith
  have weak (k : Fin p.n) (hk : ⟪point x B t,x k⟫ ≤ 1/64) : ⟪W,x k⟫ ≤ S⁻¹/64 := by
    rw [hW,real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left hk (inv_pos.mpr hSp).le]
  have hi' := weak i hcurri
  have hj' := weak j (by linarith only [htau,hcurr])
  have hinv : S⁻¹ ≤ 2 := by rw [inv_eq_one_div,div_le_iff₀ hSp]; linarith
  have hdef := mean_deficit x (row_norm D hR) c hc hs i (hi'.trans (by linarith))
  change ‖W‖^2 ≤ _ at hdef
  have hci := mul_le_mul_of_nonneg_left (hc₀ i) (inv_pos.mpr hSp).le
  change S⁻¹*(1/2) ≤ c i at hci
  have hgeom := pow_le_pow_left₀ (by positivity) (three_margin D hR c hc hs j i) 2
  change _ ≤ ‖x j+x i+W‖^2 at hgeom
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,real_inner_comm W (x j),
    real_inner_comm W (x i)] at hgeom
  have horder : U⁻¹ ≤ S⁻¹ := inv_anti₀ hSp hbound
  have hU' : 1/(16*U)=U⁻¹/16 := by ring
  rw [hU'] at hg ⊢
  nlinarith only [hg,hgeom,hi',hj',horder,hdef,hci,
    pow_le_pow_left₀ (norm_nonneg _) (row_norm D hR i) 2,
    pow_le_pow_left₀ (norm_nonneg _) (row_norm D hR j) 2]


lemma weak_horizon {p : Params} (D : Instance p) (hR : 0 < p.R) (hγ : 0 < p.γ)
    {B θ m U : ℝ} (hB : 0 < B) (hθ : 0 < θ) (hm : 0 < m) (hU : 1 ≤ U)
    (hg : 3-1/(16*U) ≤ 9*(p.γ/p.R)^2) (T : ℕ) (hT : T=⌈128*U⌉₊+3)
    (hsize : (p.n:ℝ)*θ ≤ (1/(16*U))*m/8)
    (htau : 1/(B*θ) ≤ min (1/128) ((1/(16*U))*m/4))
    (hbound : total (row D.val) B T ≤ U)
    (hmass : ∀ t<T,m ≤ ∑ i,weight (row D.val) B t i) : False := by
  let x := row D.val
  let L := ⌈128*U⌉₊+1
  have htime : T=L+2 := by dsimp only [L]; omega
  have hUp : 0 < U := lt_of_lt_of_le zero_lt_one hU
  have hk : 0 < 1/(16*U) := by positivity
  have hk' : 1/(16*U) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith
  have h₀ := total_mono x B (show L+1 ≤ T by omega)
  have h₁ : 0 ≤ total x B 1 := Finset.sum_nonneg fun i _ => coeff_nonneg _ _ _ _
  have hL : 128*U < (L:ℝ) := by
    dsimp only [L]; push_cast; linarith only [Nat.le_ceil (128*U)]
  have hfinal : total x B (L+1)-total x B 1 < (L:ℝ)*(1/128) := by linarith
  obtain ⟨k,hkL,hh⟩ := SeparableLogisticWindowHorizon.short_mass L (S := fun k => total x B (k+1))
    (M := 1/128) (by simpa using hfinal)
  let t := k+1
  have ht : 1 ≤ t := by dsimp only [t]; omega
  have htT : t+1<T := by dsimp only [t]; omega
  change total x B (t+1)-total x B t < 1/128 at hh
  rw [total_succ] at hh
  have hsmall : (∑ i,weight x B t i) ≤ 1/128 := by linarith
  have hfeas (i) : 0 ≤ ⟪point x B t,x i⟫ := by
    by_contra! h
    have hh' := Real.sigmoid_monotone (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hB.le h.le))
    have hw : 1/2 ≤ weight x B t i := by simpa [weight] using hh'
    have hs := Finset.single_le_sum (f := weight x B t) (fun j _ => Real.sigmoid_nonneg _) (Finset.mem_univ i)
    linarith
  exact acute_step x t (row_norm D hR) hB hθ hm hk hk' (by simpa using hsize)
    (le_trans htau (min_le_right _ _)) hfeas (hmass _ (by omega)) (hmass _ htT)
    (fun i hi j hj => weak_step D hR hγ hB hθ hUp hg (le_trans htau (min_le_left _ _)) t ht
      ((total_mono x B (by omega : t ≤ T)).trans hbound) hsmall i j hi hj)

end LongTails.Proofs.SeparableLogisticWeakPairs
