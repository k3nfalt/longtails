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

end LongTails.Proofs.SeparableLogisticWeakPairs
