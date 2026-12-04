import LongTails.Proofs.SeparableLogisticReferenceChain

open LongTails.Proofs.SeparableLogisticTrajectory
open LongTails.Proofs.SeparableLogisticCoverage

open LongTails.Proofs.SeparableLogisticReferenceChain
open LongTails.Proofs.SeparableLogisticWeakPairs
open scoped RealInnerProductSpace

namespace LongTails.Proofs.SeparableLogisticChainRoot

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
lemma first_mass (x : ι → E) (B : ℝ) {t : ℕ} (ht : 1≤t) :
    (Fintype.card ι:ℝ)/2 ≤ total x B t := by
  have h := total_mono x B ht
  simpa [total,coeff,weight,point,div_eq_mul_inv] using h

noncomputable def root (x : ι → E) {B θ m U e : ℝ} {t : ℕ} (ht : 1≤t)
    (hB : 0<B) (hθ : 0<θ) (he : 0≤e) (hx : ∀ i,‖x i‖≤1)
    (hm : m≤total x B t) (htau : 1/(B*θ)≤(total x B t)/2)
    (hU : total x B t≤U) (hmass : (Fintype.card ι:ℝ)*θ<∑ i,weight x B t i) :
    Chain x B m (1/(4*U)) e t 1 := by
  have hex : ∃ i, i∈touch x B θ t := by
    by_contra! h
    have hb := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => show weight x B t i ≤ θ from
      le_of_not_ge (fun he => h i (Finset.mem_filter.mpr ⟨Finset.mem_univ i,he⟩)))
    simpa using (not_lt_of_ge hb (by simpa using hmass))
  let i := Classical.choose hex
  have hi : i∈touch x B θ t := Classical.choose_spec hex
  let S := total x B t
  let c := fun k => S⁻¹*coeff x B t k
  let W := ∑ k,c k • x k
  have hc₀ (k : ι) : 1/2 ≤ coeff x B t k := by
    have h := coeff_mono x B k ht
    simpa [coeff,weight,point] using h
  have hS : 1/2 ≤ S := (hc₀ i).trans (Finset.single_le_sum (fun k _ => coeff_nonneg x B t k) (Finset.mem_univ i))
  have hSp : 0 < S := by linarith
  have hc (k) : 0 ≤ c k := mul_nonneg (inv_pos.mpr hSp).le (coeff_nonneg _ _ _ _)
  have hs : ∑ k,c k=1 := by dsimp only [c]; rw [← Finset.mul_sum]; exact inv_mul_cancel₀ hSp.ne'
  have hW : W=S⁻¹ • point x B t := by rw [point_eq,Finset.smul_sum]; simp [W,c,mul_smul]
  have hscore := margin_touched x hB hθ _ i (Finset.mem_filter.mp hi).2
  have hwk : ⟪W,x i⟫≤1/2 := by
    rw [hW,real_inner_smul_left,← div_eq_inv_mul,div_le_iff₀ hSp]
    linarith only [hscore,htau]
  have hdef := mean_deficit x hx c hc hs i hwk
  have hci : 1/(4*U) ≤ c i/2 := by
    have hp : (0:ℝ)<U := hSp.trans_le hU
    have h₁ := mul_le_mul_of_nonneg_left (hc₀ i) (inv_pos.mpr hSp).le
    have h₂ : U⁻¹ ≤ S⁻¹ := inv_anti₀ hSp hU
    dsimp only [c]; rw [one_div,mul_inv_rev]
    linarith
  refine ⟨S,hm,c,hc,by simpa using hs,?_,?_⟩
  · change ‖W‖^2≤_ at hdef ⊢
    simp only [Nat.cast_one,one_mul]
    linarith only [hci,hdef,he]
  · intro j
    change S*⟪W,x j⟫ ≤ _
    rw [hW,real_inner_smul_left,← mul_assoc,mul_inv_cancel₀ hSp.ne',one_mul]

end LongTails.Proofs.SeparableLogisticChainRoot
