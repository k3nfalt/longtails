import Mathlib.Tactic

namespace LongTails.Proofs.FrozenAxialFeasibility

variable {ι : Type*} [Fintype ι]

def Repairable (d m : ι → ℝ) : Prop := ∃ y : ℝ, ∀ i, 0 < m i + d i * y

def Deficit (d m : ι → ℝ) : Prop :=
  ∃ (i j : ι) (a : ℝ), 0 ≤ a ∧ a ≤ 1 ∧ a*d i + (1-a)*d j = 0 ∧
    a*m i + (1-a)*m j < 0

omit [Fintype ι] in
lemma deficit_excludes {d m : ι → ℝ} (h : Deficit d m) : ¬ Repairable d m := by
  obtain ⟨i,j,a,ha,hb,hd,hm⟩ := h
  rintro ⟨y,hy⟩
  have H := add_nonneg (mul_nonneg ha (hy i).le)
    (mul_nonneg (sub_nonneg.mpr hb) (hy j).le)
  nlinarith only [H,hm,congrArg (· * y) hd]

lemma interval {d m : ι → ℝ} (hpos : ∃ i, 0 < d i) (hneg : ∃ j, d j < 0)
    (hz : ∀ i, d i = 0 → 0 < m i)
    (hp : ∀ i j, 0 < d i → d j < 0 → -(m i)/d i < -(m j)/d j) :
    Repairable d m := by
  classical
  let P := Finset.univ.filter (fun i => 0 < d i)
  let N := Finset.univ.filter (fun i => d i < 0)
  have hP : P.Nonempty := by
    obtain ⟨i,hi⟩ := hpos
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  have hN : N.Nonempty := by
    obtain ⟨i,hi⟩ := hneg
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  let f := fun i => -(m i)/d i
  obtain ⟨i,hi,hmax⟩ := Finset.exists_max_image P f hP
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image N f hN
  have hh : f i < f j := hp i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  obtain ⟨c,hc,hc'⟩ := exists_between hh
  refine ⟨c,fun l => ?_⟩
  rcases lt_trichotomy (d l) 0 with hn | h0 | hpp
  · have hl := hc'.trans_le (hmin l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩))
    have hh' := (lt_div_iff_of_neg hn).mp hl
    linarith only [hh',mul_comm c (d l)]
  · simpa [h0] using hz l h0
  · have hl := (hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpp⟩)).trans_lt hc
    have hh' := (div_lt_iff₀ hpp).mp hl
    linarith only [hh',mul_comm c (d l)]

lemma dichotomy {d m : ι → ℝ} (hpos : ∃ i, 0 < d i) (hneg : ∃ j, d j < 0)
    (hz : ∀ i, d i = 0 → m i ≠ 0)
    (hp : ∀ i j, 0 < d i → d j < 0 → (-d j)*m i + d i*m j ≠ 0) :
    Repairable d m ∨ Deficit d m := by
  classical
  by_cases z : ∃ i, d i = 0 ∧ m i < 0
  · obtain ⟨i,hi,hm⟩ := z
    exact Or.inr ⟨i,i,1,zero_le_one,le_rfl,by simp [hi],by simpa using hm⟩
  push Not at z
  by_cases b : ∃ i j, 0 < d i ∧ d j < 0 ∧ (-d j)*m i + d i*m j < 0
  · obtain ⟨i,j,hi,hj,hh⟩ := b
    have h : 0 < d i - d j := by linarith
    have he : 1 - (-d j)/(d i-d j) = d i/(d i-d j) := by field_simp; ring
    refine Or.inr ⟨i,j,(-d j)/(d i-d j),div_nonneg (neg_nonneg.mpr hj.le) h.le,
      (div_le_one h).mpr (by linarith),?_,?_⟩
    · rw [he]
      field_simp
      ring
    · rw [he,div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
      exact div_neg_of_neg_of_pos hh h
  push Not at b
  apply Or.inl (interval hpos hneg (fun i he => lt_of_le_of_ne (z i he) (hz i he).symm) ?_)
  intro i j hi hj
  have h := lt_of_le_of_ne (b i j hi hj) (hp i j hi hj).symm
  rw [div_lt_iff₀ hi,div_mul_eq_mul_div,lt_div_iff_of_neg hj]
  linarith

end LongTails.Proofs.FrozenAxialFeasibility
