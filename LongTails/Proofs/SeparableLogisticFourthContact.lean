import LongTails.Proofs.SeparableLogisticFourthExposure
import LongTails.Proofs.SeparableLogisticWeakPairs

namespace LongTails.Proofs.SeparableLogisticFourthContact

open SeparableLogisticTrajectory SeparableLogisticCoverage SeparableLogisticWeakPairs
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma scores {n : ℕ} (x : Fin n → E) (hx : ∀ k,‖x k‖≤1) {B θ m κ : ℝ} (bp : 0<B) (tp : 0<θ)
    (mp : 0<m) (kp : 0<κ) (ku : κ≤1) (t : ℕ) (size : (n:ℝ)*θ≤κ*m/8) (coal : 1/(B*θ)≤κ*m/4)
    (feas : ∀ k,0≤⟪point x B t,x k⟫) (mf : m≤∑ k,weight x B t k) (mn : m≤∑ k,weight x B (t+1) k) :
    ∃ i j,⟪x i,x j⟫<κ ∧ ⟪point x B t,x i⟫≤1/(B*θ) ∧
      ⟪point x B t,x j⟫≤1/(B*θ)+n*θ+max 0 (-⟪x i,x j⟫)*(∑ k,weight x B t k) := by
  classical
  have pair : ∃ j∈touch x B θ (t+1),∃ l∈touch x B θ t,⟪x l,x j⟫<κ := by
    by_contra! no
    exact acute_step x t hx bp tp mp kp ku (by simpa using size) coal feas mf mn no
  obtain ⟨j,hj,l,hl,weak⟩:=pair
  let A:=touch x B θ t
  obtain ⟨i,hi,smallest⟩:=A.exists_min_image (fun a=>⟪x a,x j⟫) ⟨l,hl⟩
  let b:=max 0 (-⟪x i,x j⟫)
  have bn : 0≤b:=le_max_left _ _
  have terms k : -b*weight x B t k-θ≤weight x B t k*⟪x k,x j⟫ := by
    have qp : 0≤weight x B t k := Real.sigmoid_nonneg _
    by_cases memb : k∈A
    · have low : -b≤⟪x k,x j⟫ := by linarith only [smallest k memb,le_max_right 0 (-⟪x i,x j⟫)]
      nlinarith only [mul_le_mul_of_nonneg_left low qp,tp]
    · have cold : weight x B t k≤θ := le_of_not_ge fun a=>memb (Finset.mem_filter.mpr ⟨Finset.mem_univ _,a⟩)
      have norm:=mul_le_mul (hx k) (hx j) (norm_nonneg _) zero_le_one
      have ip:=(abs_le.mp (abs_real_inner_le_norm (x k) (x j))).1
      nlinarith only [cold,mul_nonneg bn qp,mul_le_mul_of_nonneg_left
        (show -1≤⟪x k,x j⟫ by linarith only [norm,ip]) qp]
  have fee:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>terms k)
  simp only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at fee
  have next:=margin_touched x bp tp (t+1) j (Finset.mem_filter.mp hj).2
  change ⟪point x B t+∑ k,weight x B t k • x k,x j⟫≤_ at next
  rw [inner_add_left,sum_inner] at next
  simp only [real_inner_smul_left] at next
  refine ⟨i,j,(smallest l hl).trans_lt weak,margin_touched x bp tp _ _ (Finset.mem_filter.mp hi).2,?_⟩
  change _≤1/(B*θ)+n*θ+b*_
  linarith only [fee,next]

end LongTails.Proofs.SeparableLogisticFourthContact
