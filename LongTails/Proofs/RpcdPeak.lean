import LongTails.Proofs.RpcdFlow
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

open Real Set

namespace LongTails.Proofs.Rpcd

def bend (x : ℝ) : ℝ := x * exp (-x)

def support (c x : ℝ) : ℝ := (1+x) * exp (-x) + c*x

lemma bend_up {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    bend x ≤ bend y := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (x-y)) (hx.trans hxy)
  have h : x ≤ y * exp (x-y) := by nlinarith
  unfold bend
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (-x)).le
  rwa [mul_assoc, ← exp_add, show x-y + -x = -y by ring] at hh

lemma bend_down {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    bend y ≤ bend x := by
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (by linarith : 0 ≤ x)
  have h : y ≤ x * exp (y-x) := by nlinarith
  unfold bend
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (-y)).le
  rwa [mul_assoc, ← exp_add, show y-x + -y = -x by ring] at hh

lemma support_deriv (c x : ℝ) :
    HasDerivAt (support c) (c - bend x) x := by
  have h := hasDerivAt_id' x
  apply (((h.const_add 1).mul (h.neg.exp)).add (h.const_mul c)).congr_deriv
  unfold bend
  simp
  ring

lemma support_up {x y c : ℝ} (h : x ≤ y) (hb : ∀ t ∈ Icc x y, bend t ≤ c) :
    support c x ≤ support c y := by
  have hm : MonotoneOn (support c) (Icc x y) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => c - bend t)
      (convex_Icc _ _) (fun t _ => (support_deriv c t).continuousAt.continuousWithinAt)
      (fun t _ => (support_deriv c t).hasDerivWithinAt)
      (fun t ht => sub_nonneg.mpr (hb _ (interior_subset ht)))
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma support_down {x y c : ℝ} (h : x ≤ y) (hb : ∀ t ∈ Icc x y, c ≤ bend t) :
    support c y ≤ support c x := by
  have hm : AntitoneOn (support c) (Icc x y) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t => c - bend t)
      (convex_Icc _ _) (fun t _ => (support_deriv c t).continuousAt.continuousWithinAt)
      (fun t _ => (support_deriv c t).hasDerivWithinAt)
      (fun t ht => sub_nonpos.mpr (hb _ (interior_subset ht)))
  exact hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h

lemma exp_pivot : 20/121 ≤ exp (-(9/5)) ∧ exp (-(9/5)) ≤ 1/6 := by
  have h : exp (9/5) ^ 5 = exp 1 ^ 9 := by
    rw [← exp_nat_mul, ← exp_nat_mul, show (↑(5:ℕ) : ℝ) * (9/5) = (↑(9:ℕ) : ℝ) * 1 by norm_num]
  have hi : exp (9/5) ≤ 121/20 := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (by norm_num : (0:ℝ) ≤ 121/20)
    rw [h]
    exact (pow_le_pow_left₀ (exp_pos 1).le exp_one_lt_d9.le 9).trans (by norm_num)
  have lo : 6 ≤ exp (9/5) := by
    apply le_of_pow_le_pow_left₀ (by decide : (5:ℕ) ≠ 0) (exp_pos _).le
    rw [h]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le 9)
  rw [exp_neg, ← one_div]
  constructor <;> field_simp <;> linarith

lemma support_big {x : ℝ} (hx : 1 ≤ x) : 1 ≤ support (3/10) x := by
  have he : support (bend (9/5)) (9/5) ≤ support (bend (9/5)) x := by
    rcases le_total x (9/5) with h|h
    · exact support_down h fun _ ht => bend_down (hx.trans ht.1) ht.2
    · exact support_up h fun _ ht => bend_down (by norm_num) ht.1
  unfold support at *
  unfold bend at he
  have hl := exp_pivot.1
  have hu := exp_pivot.2
  nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hx)]

lemma support_bound {x : ℝ} (hx : 0 ≤ x) : 1 ≤ support (3/10) x := by
  rcases le_total 1 x with h|h
  · exact support_big h
  rcases le_total (bend x) (3/10) with hc|hc
  · have hh : 1 = support (3/10) 0 := by simp [support]
    exact hh.le.trans (support_up hx fun _ ht => (bend_up ht.1 ht.2 h).trans hc)
  · exact (support_big le_rfl).trans
      (support_down h fun _ ht => hc.trans (bend_up hx ht.1 ht.2))

def shape (x : ℝ) : ℝ := (1 - (1+x)*exp (-x)) / x

lemma shape_pos {x : ℝ} (hx : 0 ≤ x) : 0 ≤ shape x := by
  apply div_nonneg _ hx
  rw [exp_neg, ← div_eq_mul_inv, sub_nonneg, div_le_iff₀ (exp_pos x), one_mul, add_comm]
  exact add_one_le_exp x

lemma shape_small {x : ℝ} (hx : 0 ≤ x) : shape x ≤ x := by
  rcases hx.eq_or_lt with h|h
  · simp [shape, ← h]
  apply (div_le_iff₀ h).mpr
  nlinarith [mul_le_mul_of_nonneg_left (add_one_le_exp (-x)) (by linarith : 0 ≤ 1+x)]

lemma shape_large {x : ℝ} (hx : 0 ≤ x) : x * shape x ≤ 1 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  rw [shape, mul_div_cancel₀ _ h.ne']
  exact sub_le_self _ (mul_nonneg (by linarith) (exp_pos _).le)

lemma shape_upper {x : ℝ} (hx : 0 ≤ x) : shape x ≤ 3/10 := by
  rcases hx.eq_or_lt with h|h
  · simpa [← h, shape] using (show (0:ℝ) ≤ 3/10 by norm_num)
  apply (div_le_iff₀ h).mpr
  have hh := support_bound hx
  unfold support at hh
  linarith

lemma shape_two : 29/100 ≤ shape 2 := by
  have h : (50/7:ℝ) ≤ exp 2 := by
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  rw [shape, exp_neg, ← div_eq_mul_inv]
  field_simp
  linarith

lemma peak_exists : ∃ z ∈ Icc (1/4:ℝ) 4, ∀ x : ℝ, 0 ≤ x → shape x ≤ shape z := by
  have hc : ContinuousOn shape (Icc (1/4:ℝ) 4) := by
    refine ContinuousOn.div (by fun_prop) continuousOn_id ?_
    intro x hx
    change x ≠ 0
    linarith [hx.1]
  obtain ⟨z,hz,hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (1/4:ℝ) 4).Nonempty from ⟨2, by norm_num⟩) hc
  refine ⟨z, hz, fun x hx => ?_⟩
  have hl := shape_two.trans (hm (show (2:ℝ) ∈ Icc (1/4:ℝ) 4 by norm_num))
  rcases le_total x (1/4) with h|h
  · linarith [shape_small hx]
  rcases le_total x 4 with h'|h'
  · exact hm ⟨h,h'⟩
  · nlinarith [shape_large hx, shape_pos hx]

def peak : ℝ := Classical.choose peak_exists

def amplitude : ℝ := shape peak

lemma peak_mem : peak ∈ Icc (1/4:ℝ) 4 := (Classical.choose_spec peak_exists).1

lemma shape_le {x : ℝ} (hx : 0 ≤ x) : shape x ≤ amplitude :=
  (Classical.choose_spec peak_exists).2 x hx

lemma amplitude_range : 29/100 ≤ amplitude ∧ amplitude ≤ 3/10 :=
  ⟨shape_two.trans (shape_le (by norm_num)), shape_upper (by linarith [peak_mem.1])⟩

lemma profile_eq (s v : ℝ) :
    profile s v 1 = (1-s) * exp (-v) - s * shape v := by
  by_cases hv : v = 0
  · simp [hv, profile, shape]
  simp only [profile, hv, ↓reduceIte, mul_one, shape]
  field_simp
  ring

lemma profile_mem {s v : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hv : 0 ≤ v) :
    -(s * amplitude) ≤ profile s v 1 ∧ profile s v 1 ≤ 1-s := by
  rw [profile_eq]
  have he := exp_le_one_iff.mpr (neg_nonpos.mpr hv)
  constructor
  · linarith [mul_nonneg (sub_nonneg.mpr hu) (exp_pos (-v)).le,
      mul_le_mul_of_nonneg_left (shape_le hv) hs]
  · linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu), mul_nonneg hs (shape_pos hv)]

lemma profile_scale {s v : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) (hv : 0 ≤ v) :
    |v * profile s v 1| ≤ 1 := by
  have he : v * exp (-v) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos v)]
    linarith [add_one_le_exp v]
  rw [profile_eq, abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hu) (mul_nonneg hv (exp_pos (-v)).le),
      mul_le_mul_of_nonneg_left (shape_large hv) hs]
  · nlinarith [mul_nonneg hs (mul_nonneg hv (shape_pos hv)),
      mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu)]

end LongTails.Proofs.Rpcd

end

noncomputable section

namespace LongTails.Proofs.Rpcd

def boost (a : ℝ) : ℝ := 1/(8*a) + 13/4

def slack (a : ℝ) : ℝ := 12*a^2/(1+12*a)

def charge (a : ℝ) : ℝ := boost a * a + (boost a + (slack a)⁻¹)*a^2/2

def factor (a : ℝ) : ℝ := amplitude^2 + 10*a/(1+31*a)

lemma factor_mem {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/10) :
    0 < factor a ∧ factor a ≤ 1/3+1/1000 := by
  obtain ⟨hl,hh⟩ := amplitude_range
  have he : 10*a/(1+31*a) ≤ 10/41 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith)
  unfold factor
  constructor
  · have hm : 0 < amplitude := by linarith
    positivity
  · nlinarith

lemma factor_low {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/10) :
    (a+slack a+(1-a)*charge a)*(1+boost a) ≤
      factor a*(1+boost a+a*boost a)*(1+(1-a)) := by
  have he : 0 ≤ 1-10*a := by linarith
  have hn (i : ℕ) := mul_nonneg (pow_nonneg ha.le i) he
  have hm : 1/12 ≤ amplitude^2 := by nlinarith [amplitude_range.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (add_le_add hm (le_refl (10*a/(1+31*a))))
      (by unfold boost; positivity : 0 ≤ 1+boost a+a*boost a))
    (by linarith : 0 ≤ 1+(1-a)))
  unfold charge boost slack
  field_simp
  linarith only [hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, pow_pos ha 7]

lemma factor_high {a : ℝ} (ha : 0 < a) (hu : a ≤ 1/10) :
    1+(boost a+(boost a)^2*slack a)*((1-a)*amplitude)^2+charge a ≤
      factor a*(1+boost a+a*boost a) := by
  have he : 0 ≤ 1-10*a := by linarith
  have hn (i : ℕ) := mul_nonneg (pow_nonneg ha.le i) he
  have hm : 1/12 ≤ amplitude^2 := by nlinarith [amplitude_range.1]
  have hw : (boost a+(boost a)^2*slack a)*(1-a)^2 ≤ 1+boost a+a*boost a := by
    unfold boost slack
    field_simp
    linarith only [hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, pow_pos ha 7]
  have hv : 1+(boost a+(boost a)^2*slack a)*(1-a)^2*(1/12)+charge a ≤
      (1/12+10*a/(1+31*a))*(1+boost a+a*boost a) := by
    unfold charge boost slack
    field_simp
    linarith only [hn 1, hn 2, hn 3, hn 4, hn 5, hn 6, pow_pos ha 7]
  unfold factor
  linarith only [hv, mul_nonneg (sub_nonneg.mpr hw) (sub_nonneg.mpr hm)]

end LongTails.Proofs.Rpcd

end
