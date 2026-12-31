import LongTails.Proofs.PowerMarginErosionRelease

open Real MeasureTheory ProbabilityTheory Finset Module
open scoped RealInnerProductSpace

namespace LongTails.Proofs.PowerMarginErosion
open PowerMarginWindows SymmetricReverseFisherGaussian

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {ι : Type}

structure Hits (L α m s : ℝ) (a : ι → E) (b : ι → ℝ) (x : E) : Prop where
  exists_set : ∃ (S : Finset ι) (w : ι → ℝ),
    m ≤ S.card ∧
    (∀ i ∉ S, ⟪a i,x⟫ ≤ b i) ∧
    (∀ i ∈ S, 1 ≤ w i ∧ w i ≤ exp L ∧ |⟪a i,x⟫-b i| * w i ≤ α) ∧
    (∀ J ⊆ S, (∫ z, bump J (fun i => w i • a i) z ∂stdGaussian E) ≤
      exp (4*L*s-J.card))

variable {L α m s : ℝ} {a : ι → E} {b : ι → ℝ} {x : E}

lemma Hits.change [Fintype ι] {v : E} (hv : ‖v‖ = 1)
    (hL : 1 ≤ L) (hn : Fintype.card ι ≤ exp L) (ha : ∀ i, ‖a i‖ ≤ 1)
    (y : E) (h : Hits L α m s a b (redraw v (x,y))) :
    Hits L α m (s+1) (fun i => off v (a i))
      (fun i => b i - ⟪v,y⟫*⟪a i,v⟫) x := by
  obtain ⟨S,w,hs,ht,hw,hg⟩ := h.exists_set
  refine ⟨S,w,hs,fun i hi => ?_,fun i hi => ?_,fun J hJ => ?_⟩
  · have he := ht i hi
    rw [off_redraw] at he
    exact le_sub_iff_add_le.mpr he
  · have he := hw i hi
    rw [off_redraw,add_sub_assoc,←neg_sub,←sub_eq_add_neg] at he
    exact he
  let r := exp (-(2*L))
  have hr : r ∈ Set.Ioc (0:ℝ) 1 := ⟨exp_pos _,exp_le_one_iff.mpr (by linarith)⟩
  have hm : ∑ i ∈ J, (r*‖w i • a i‖)^2 ≤ 1 := by
    have h₁ (i) (hi : i ∈ J) : r * ‖w i • a i‖ ≤ exp (-L) := by
      obtain ⟨h₁,h₂,_⟩ := hw i (hJ hi)
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith only [h₁] : 0 < w i)]
      have h₃ := (mul_le_of_le_one_right (by linarith : 0 ≤ w i) (ha i)).trans h₂
      refine (mul_le_mul_of_nonneg_left h₃ hr.1.le).trans_eq ?_
      unfold r
      rw [←exp_add]
      congr 1
      ring
    have he := sum_le_sum (s:=J) fun i hi =>
      pow_le_pow_left₀ (mul_nonneg hr.1.le (norm_nonneg _)) (h₁ i hi) 2
    rw [sum_const,nsmul_eq_mul] at he
    have hc : (J.card:ℝ) ≤ exp L :=
      (Nat.cast_le.mpr (card_le_univ J)).trans hn
    refine he.trans ((mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans ?_)
    rw [sq,←exp_add,←exp_add,exp_le_one_iff]
    linarith
  have he := (bump_release hr hv J (fun i => w i • a i) hm).trans (hg J hJ)
  simp_rw [off_smul] at he
  refine le_trans ((le_div_iff₀' (mul_pos hr.1 (exp_pos _))).mpr he) ?_
  unfold r
  rw [←exp_add,←exp_sub,exp_le_exp]
  linarith

lemma Hits.count (hα : 0 ≤ α) (h : Hits L α m s a b x) :
    ∃ (S J : Finset ι), m ≤ S.card ∧ (J.card:ℝ) ≤ 8*L*s ∧
      (∀ i ∉ J, ⟪a i,x⟫ ≤ b i + 4*α*‖a i‖) ∧
      ∀ i ∈ S, i ∉ J → exp (-(L+2)) ≤ ‖a i‖ ∧ b i - 4*α*‖a i‖ ≤ ⟪a i,x⟫ := by
  obtain ⟨S,w,hs,ht,hw,hg⟩ := h.exists_set
  let J := S.filter fun i => ‖w i • a i‖ ≤ 1/4
  have ha (i) (hi : i ∈ S) (hj : i ∉ J) :
      exp (-(L+2)) ≤ ‖a i‖ ∧ |⟪a i,x⟫-b i| ≤ 4*α*‖a i‖ := by
    obtain ⟨h₁,h₂,h₃⟩ := hw i hi
    have hp : 0 < w i := by linarith
    have h₄ : 1/4 < ‖w i • a i‖ :=
      not_le.mp fun h' => hj (mem_filter.mpr ⟨hi,h'⟩)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h₄
    constructor
    · apply le_of_mul_le_mul_left _ (exp_pos L)
      rw [←exp_add,show L + -(L+2) = -2 by ring,exp_neg,inv_eq_one_div]
      refine le_trans ?_ (h₄.le.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
      apply one_div_le_one_div_of_le (by norm_num)
      rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
      nlinarith [add_one_le_exp 1]
    · apply le_of_mul_le_mul_right _ hp
      have hα : 0 ≤ α := (mul_nonneg (abs_nonneg _) hp.le).trans h₃
      linarith only [h₃,mul_le_mul_of_nonneg_left h₄.le hα]
  refine ⟨S,J,hs,?_,fun i hi => ?_,fun i hi hj => ?_⟩
  · have hb := bump_cost J (fun i => w i • a i) (fun i hi => (mem_filter.mp hi).2)
    have hl := exp_le_exp.mp (hb.trans (hg J (filter_subset _ _)))
    linarith
  · by_cases hi' : i ∈ S
    · linarith [(abs_le.mp (ha i hi' hi).2).2]
    exact le_trans (ht i hi') (le_add_of_nonneg_right (by positivity))
  · exact ⟨(ha i hi hj).1,by linarith [(abs_le.mp (ha i hi hj).2).1]⟩

end LongTails.Proofs.PowerMarginErosion
