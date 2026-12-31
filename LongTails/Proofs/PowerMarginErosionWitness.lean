import LongTails.Proofs.PowerMarginErosionBound

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

def Pivots (S : Finset ι) (a : ι → E) :=
  ∀ J ⊆ S, J.Nonempty → ∃ i ∈ J, ∃ v, ‖v‖ = 1 ∧ 16 ≤ ⟪v,a i⟫ ∧
    ∀ j ∈ J, j ≠ i → ⟪v,a j⟫ = 0

variable {S : Finset ι} {a : ι → E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma Pivots.witness (h : Pivots S a) (J : Finset ι) (hj : J ⊆ S) :
    ∃ l : List (E × ι), l.length = J.card ∧ separated 1 l ∧
      (∀ z ∈ l, z.2 ∈ J ∧ z.1 = a z.2) ∧
      ∀ x : E, bump J a x = row 1 (fun _ => 0) l x := by
  classical
  induction J using Finset.strongInductionOn with
  | _ J ih =>
    rcases J.eq_empty_or_nonempty with he|he
    · subst J
      exact ⟨[],by simp [separated,bump,row]⟩
    obtain ⟨i,hi,v,hv,h₁,h₂⟩ := h J hj he
    obtain ⟨l,hl,hs,hm,hr⟩ := ih (J.erase i) (erase_ssubset hi) ((erase_subset _ _).trans hj)
    refine ⟨(a i,i)::l,by rw [List.length_cons,hl,card_erase_add_one hi],
      ⟨hs,v,hv,by simpa using h₁,?_⟩,?_,?_⟩
    · intro z hz
      obtain ⟨h₃,h₄⟩ := hm z hz
      rw [h₄]
      exact h₂ _ (mem_erase.mp h₃).2 (mem_erase.mp h₃).1
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨hi,rfl⟩
      exact ⟨(mem_erase.mp (hm z hz).1).2,(hm z hz).2⟩
    · intro x
      rw [row_cons,←hr,bump,bump,←add_sum_erase J _ hi,neg_add,exp_add]
      simp only [weight,sub_zero,div_one,real_inner_comm x (a i)]

lemma Pivots.bound (h : Pivots S a) (J : Finset ι) (hj : J ⊆ S) :
    (∫ x, bump J a x ∂stdGaussian E) ≤ exp (-(J.card:ℝ)) := by
  obtain ⟨l,hl,hs,_,hr⟩ := h.witness J hj
  simp_rw [hr]
  refine (row_average zero_lt_one _ _ hs).trans ?_
  rw [hl,show -(J.card:ℝ) = (J.card:ℝ)*(-1) by ring,exp_nat_mul]
  apply pow_le_pow_left₀ (by norm_num)
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (exp_pos _) (by linarith [exp_one_lt_d9])

end LongTails.Proofs.PowerMarginErosion
