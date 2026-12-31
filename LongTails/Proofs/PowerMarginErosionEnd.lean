import LongTails.Proofs.PowerMarginErosionBranch

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

namespace Field
variable [Fintype ι] {R : Field ι E} {L α m s z u p C : ℝ}

noncomputable def bill (R : Field ι E) (m s u p : ℝ) :=
  p*((Fintype.card ι:ℝ)-R.I.card-m)+s*(u/64)

lemma Valid.ceiling_count (h : R.Valid L α m s z) (hL : 1 ≤ L) (hα : 0 < α)
    (hz : 4*α*(L+5) ≤ z ∨ (Fintype.card ι:ℝ) ≤ s) {x : E} (hx : x ∈ R.U) :
    ((R.beyond α x).card:ℝ) ≤ 8*L*s ∧
    m ≤ (Fintype.card ι:ℝ)-R.I.card+(R.flags x).card+8*L*s := by
  classical
  obtain ⟨S,J,hs,hj,ht,hw⟩ := ((h.hit _ hx).count hα.le)
  have hh : R.beyond α x ⊆ J := fun i hi => by
    by_contra h'
    exact not_lt.mpr (ht i h') (mem_filter.mp hi).2
  refine ⟨(Nat.cast_le.mpr (card_le_card hh)).trans hj,?_⟩
  rcases hz with hz|hz
  · have hk : S ⊆ (univ \ R.I) ∪ R.flags x ∪ J := by
      intro i hi
      by_cases hj : i ∈ J
      · exact mem_union_right _ hj
      apply mem_union_left
      by_cases hh : i ∈ R.I
      · exact mem_union_right _ (mem_filter.mpr ⟨hh,
          ((h.ceil i hh).finish hα hz (hw i hi hj).1).trans_le (hw i hi hj).2⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _,hh⟩)
    have hl := ((card_le_card hk).trans (card_union_le _ _)).trans
      (Nat.add_le_add_right (card_union_le _ _) _)
    have hc : (S.card:ℝ) ≤ ((univ \ R.I).card:ℝ) + (R.flags x).card + J.card :=
      by exact_mod_cast hl
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Nat.cast_sub (card_le_univ _)] at hc
    linarith only [hs,hc,hj]
  · have hk : (R.I.card:ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr (card_le_univ _)
    have hl : (S.card:ℝ) ≤ Fintype.card ι := Nat.cast_le.mpr (card_le_univ _)
    have hp : 0 ≤ s := le_trans (by positivity) hz
    nlinarith only [hs,hk,hl,hz,hL,hp,show (0:ℝ) ≤ (R.flags x).card by positivity]

lemma Valid.terminal (h : R.Valid L α m s z) (hL : 1 ≤ L) (hα : 0 < α)
    (hs : 0 ≤ s) (hp : 0 ≤ p) (hu : 0 ≤ u) (hm : 8008*L*p ≤ u/64)
    (hz : 4*α*(L+5) ≤ z ∨ (Fintype.card ι:ℝ) ≤ s)
    (hC : exp (R.bill m s u p) ≤ C) : R.Price α p u C := by
  have hf := R.light_f hp
  have hg := R.light_g hp α h.meas
  have h₁ := (exp_pos _).le.trans hC
  have hi := integral_mono (μ:=stdGaussian E) hg.integrable (hf.integrable.const_mul C)
    fun x => by
      by_cases hx : x ∈ R.U
      swap
      · unfold g
        rw [Set.indicator_of_notMem hx]
        exact mul_nonneg h₁ (hf.pos _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hC (hf.pos _))
      rw [g,Set.indicator_of_mem hx,f,←exp_add,exp_le_exp,bill]
      obtain ⟨hb,hv⟩ := h.ceiling_count hL hα hz hx
      linarith only [mul_le_mul_of_nonneg_right hm hs,mul_le_mul_of_nonneg_left hv hp,
        mul_le_mul_of_nonneg_left hb hp,mul_nonneg hp
          (show (0:ℝ) ≤ (R.flags x).card by positivity)]
  rw [integral_const_mul] at hi
  refine hi.trans (mul_le_mul_of_nonneg_left ?_ h₁)
  have h₂ := (exp_pos _).trans_le (R.mass_f hp)
  have h₃ : (∫ x, R.f p x ∂stdGaussian E) ≤ 1 := by
    have he := integral_mono (μ:=stdGaussian E) hf.integrable (integrable_const (1:ℝ))
      (fun x => exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr hp) (Nat.cast_nonneg _)))
    simpa using he
  simpa using rpow_le_rpow_of_exponent_ge h₂ h₃ (sub_le_self (1:ℝ) hu)

end Field
end LongTails.Proofs.PowerMarginErosion
