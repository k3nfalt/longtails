import LongTails.Proofs.MeanLogisticEnergy
import LongTails.Proofs.SeparableLogisticLiftedInverse

open LongTails.Setups.SeparableLogisticLossGDExpectation Real
open scoped RealInnerProductSpace

namespace LongTails.Proofs.MeanLogistic

noncomputable section

def fade (s : ℝ) := exp (-|s|)

lemma fade_range (s : ℝ) : 0 < fade s ∧ fade s ≤ 1 :=
  ⟨exp_pos _,exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _))⟩

def slope (s : ℝ) := fade s / (1 + fade s)^2

lemma slope_eq (s : ℝ) : slope s = sigmoid s * (1 - sigmoid s) := by
  have pos (u : ℝ) (h : 0 ≤ u) : slope u = sigmoid u * (1 - sigmoid u) := by
    rw [slope,fade,abs_of_nonneg h, sigmoid_def]
    field_simp
    ring
  rcases le_total 0 s with h|h
  · exact pos _ h
  have e := pos (-s) (neg_nonneg.mpr h)
  rw [show slope (-s) = slope s by simp [slope,fade],sigmoid_neg] at e
  linarith

lemma secant (s t : ℝ) :
    ∃ u, min s t ≤ u ∧ u ≤ max s t ∧
      sigmoid (-s) - sigmoid (-t) = -(s-t)*slope u := by
  obtain ⟨u,lo,hi,h⟩ := SeparableLogisticSecants.secant s t
  refine ⟨u,lo,hi,?_⟩
  rw [sigmoid_neg, sigmoid_neg, slope_eq]
  unfold SeparableLogisticSecants.slope at h
  linarith only [h]

private lemma neg_max (x y : ℝ) : -(max x y) = min (-x) (-y) := by grind

private lemma neg_min (x y : ℝ) : -(min x y) = max (-x) (-y) := by grind

lemma fade_between {s t u : ℝ} (sign : 0 ≤ s ↔ 0 ≤ t) (lo : min s t ≤ u)
    (hi : u ≤ max s t) :
    min (fade s) (fade t) ≤ fade u ∧ fade u ≤ max (fade s) (fade t) := by
  have r : min |s| |t| ≤ |u| ∧ |u| ≤ max |s| |t| := by
    by_cases h : 0 ≤ s
    · rw [abs_of_nonneg h, abs_of_nonneg (sign.mp h),
        abs_of_nonneg ((le_min h (sign.mp h)).trans lo)]; exact ⟨lo,hi⟩
    have a := le_of_not_ge h
    have b := le_of_not_ge (mt sign.mpr h)
    rw [abs_of_nonpos a, abs_of_nonpos b, abs_of_nonpos (hi.trans (max_le a b)),
      ← neg_max, ← neg_min]
    exact ⟨neg_le_neg hi,neg_le_neg lo⟩
  unfold fade
  rw [← exp_monotone.map_min, ← exp_monotone.map_max, ← neg_max, ← neg_min]
  exact ⟨exp_le_exp.mpr (neg_le_neg r.2),exp_le_exp.mpr (neg_le_neg r.1)⟩

lemma slope_range (u : ℝ) : fade u / 4 ≤ slope u ∧ slope u ≤ fade u := by
  have ⟨h,e⟩ := fade_range u
  unfold slope
  constructor
  · exact div_le_div_of_nonneg_left h.le (by positivity) (by nlinarith)
  exact div_le_self h.le (by nlinarith)

lemma clipped_slope {q z d : ℝ} (dp : 0 < d) (qp : 0 < q)
    (large : 16 ≤ d * q) (z0 : 0 ≤ z) (z1 : z ≤ 1) :
    min 2 (q*z) ≤ q * (z/(1+z)^2) + d := by
  let w := min 2 (q*z) / q
  have wp : 0 ≤ w := by unfold w; positivity
  have wz : w ≤ z := (div_le_iff₀ qp).mpr ((min_le_right _ _).trans_eq (mul_comm q z))
  have we : w*q = min 2 (q*z) := div_mul_cancel₀ _ qp.ne'
  have wb : w*q ≤ 2 := we.trans_le (min_le_left _ _)
  have wd : 8*w ≤ d := by
    apply (mul_le_mul_iff_left₀ qp).mp
    linarith
  have m : w/(1+w)^2 ≤ z/(1+z)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h : w*z ≤ 1 := by nlinarith
    linarith only [mul_nonneg (sub_nonneg.mpr wz) (sub_nonneg.mpr h)]
  have b : w-2*w^2 ≤ w/(1+w)^2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [show 0 ≤ w^3 by positivity, show 0 ≤ w^4 by positivity]
  linarith only [we,wd,dp,mul_le_mul_of_nonneg_left (b.trans m) qp.le,
    mul_le_mul_of_nonneg_left wb wp]

variable {p : Params}

lemma update_eq (x : Rows p) (q : ℝ) (v : Point p) :
    step x (p.n*q) v = v + ∑ i, (q * sigmoid (-⟪v,x i⟫)) • x i := by
  have hn : (p.n:ℝ) ≠ 0 := by positivity
  rw [step,gradient,smul_neg,sub_neg_eq_add,smul_smul,mul_comm (p.n:ℝ) q,
    mul_assoc, mul_inv_cancel₀ hn, mul_one, Finset.smul_sum]
  simp only [smul_smul]

lemma secant_step (x : Rows p) (q : ℝ) (v w : Point p) :
    ∃ u : Fin p.n → ℝ,
      (∀ i, min ⟪v,x i⟫ ⟪w,x i⟫ ≤ u i ∧ u i ≤ max ⟪v,x i⟫ ⟪w,x i⟫) ∧
      step x (p.n*q) v - step x (p.n*q) w =
        residual x (fun i => q*slope (u i)) (v-w) := by
  choose u lo hi e using fun i => secant ⟪v,x i⟫ ⟪w,x i⟫
  refine ⟨u,fun i => ⟨lo i,hi i⟩,?_⟩
  rw [update_eq,update_eq,residual,add_sub_add_comm,← Finset.sum_sub_distrib,
    sub_eq_add_neg (v-w), ← Finset.sum_neg_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← sub_smul,← mul_sub,e,inner_sub_left,← neg_smul]
  congr 1
  ring

end

end LongTails.Proofs.MeanLogistic
