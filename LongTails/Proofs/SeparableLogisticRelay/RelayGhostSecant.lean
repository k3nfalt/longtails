import LongTails.Proofs.SeparableLogisticLiftedInverse
namespace LogisticUniformRelay
open LongTails.Proofs.SeparableLogisticSecants
lemma between_gate {a b z lo hi:ℝ} (xl:min a b≤z) (xu:z≤max a b)
    (A:Real.sigmoid a∈Set.Icc lo hi) (B:Real.sigmoid b∈Set.Icc lo hi):
    Real.sigmoid z∈Set.Icc lo hi:=by
  rcases le_total a b with h|h
  · rw [min_eq_left h] at xl;rw [max_eq_right h] at xu
    exact ⟨A.1.trans (Real.sigmoid_monotone xl),(Real.sigmoid_monotone xu).trans B.2⟩
  · rw [min_eq_right h] at xl;rw [max_eq_left h] at xu
    exact ⟨B.1.trans (Real.sigmoid_monotone xl),(Real.sigmoid_monotone xu).trans A.2⟩
lemma cold_gate {a b ν:ℝ} (A:Real.sigmoid a≤ν) (B:Real.sigmoid b≤ν):
    |Real.sigmoid a-Real.sigmoid b|≤ν*|a-b|:=by
  obtain ⟨z,hz,hy,eq⟩:=secant a b
  obtain ⟨_,up⟩:=between_gate hz hy ⟨(Real.sigmoid_pos a).le,A⟩ ⟨(Real.sigmoid_pos b).le,B⟩
  have S:=positive z
  have l:slope z≤Real.sigmoid z:=by change Real.sigmoid z*(1-Real.sigmoid z)≤Real.sigmoid z;nlinarith only [sq_nonneg (Real.sigmoid z)]
  rw [eq,abs_mul,abs_of_nonneg S.le]
  exact mul_le_mul_of_nonneg_right (l.trans up) (abs_nonneg _)
lemma hot_gate {a b ν:ℝ} (A:1-Real.sigmoid a≤ν) (B:1-Real.sigmoid b≤ν):
    |Real.sigmoid a-Real.sigmoid b|≤ν*|a-b|:=by
  have s:=cold_gate (a:=-a) (b:=-b) (ν:=ν) (by rwa [Real.sigmoid_neg]) (by rwa [Real.sigmoid_neg])
  rw [Real.sigmoid_neg,Real.sigmoid_neg,show 1-Real.sigmoid a-(1-Real.sigmoid b)= -(Real.sigmoid a-Real.sigmoid b) by ring,
    show -a- -b= -(a-b) by ring,abs_neg,abs_neg] at s
  exact s
lemma inverse_gate {a b l u:ℝ} (_lo:0≤l) (hi:u≤1)
    (A:Real.sigmoid a∈Set.Icc l u) (B:Real.sigmoid b∈Set.Icc l u):
    l*(1-u)*|a-b|≤|Real.sigmoid a-Real.sigmoid b|:=by
  obtain ⟨z,hz,hy,eq⟩:=secant a b
  obtain ⟨zl,zu⟩:=between_gate hz hy A B
  have S:=positive z
  rw [eq,abs_mul,abs_of_nonneg S.le]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact mul_le_mul zl (sub_le_sub_left zu 1) (sub_nonneg.mpr hi) (Real.sigmoid_pos z).le
lemma inverse_inner {a b:ℝ} (A:Real.sigmoid a∈Set.Icc (1/8:ℝ) (7/8))
    (B:Real.sigmoid b∈Set.Icc (1/8:ℝ) (7/8)):
    |a-b|≤10*|Real.sigmoid a-Real.sigmoid b|:=by
  obtain ⟨z,hz,hy,eq⟩:=secant a b
  obtain ⟨zl,zu⟩:=between_gate hz hy A B
  have sl:(1/10:ℝ)≤slope z:=by
    change (1/10:ℝ)≤Real.sigmoid z*(1-Real.sigmoid z)
    nlinarith only [mul_nonneg (sub_nonneg.mpr zl) (sub_nonneg.mpr zu)]
  rw [eq,abs_mul,abs_of_nonneg (positive z).le]
  nlinarith only [mul_le_mul_of_nonneg_right sl (abs_nonneg (a-b))]
end LogisticUniformRelay
