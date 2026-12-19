import LongTails.Proofs.PointwiseSospWells

namespace LongTails.Proofs.PointwiseSospLinks

open PointwiseSospProfiles PointwiseSospWells RelativeHessianGate

variable {t : ℝ}

lemma trigger_pos (ht : 0 ≤ t) :
    trigger.f t = gate (t - 1 / 2) ∧ trigger.g t = gateSlope (t - 1 / 2) ∧
    trigger.h t = gateCurvature (t - 1 / 2) ∧ trigger.j t = gateThird (t - 1 / 2) := by
  simp [-one_div, trigger, evenPart, plus, mirror, latch, gate_flat (show -t - 1 / 2 ≤ 1 / 10 by linarith)]

lemma trigger_off (ht : |t| ≤ 3 / 5) :
    trigger.f t = 0 ∧ trigger.g t = 0 ∧ trigger.h t = 0 ∧ trigger.j t = 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  simp [-one_div, trigger, evenPart, plus, mirror, latch, gate_flat (show -t - 1 / 2 ≤ 1 / 10 by linarith),
    gate_flat (show t - 1 / 2 ≤ 1 / 10 by linarith)]

lemma trigger_on (ht : 7 / 10 ≤ |t|) :
    trigger.f t = 1 ∧ trigger.g t = 0 ∧ trigger.h t = 0 ∧ trigger.j t = 0 := by
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    simp [-one_div, trigger_pos h, gate_saturated (show 1 / 5 ≤ t - 1 / 2 by linarith)]
  rw [abs_of_nonpos h] at ht
  simp [-one_div, trigger, evenPart, plus, mirror, latch, gate_flat (show t - 1 / 2 ≤ 1 / 10 by linarith),
    gate_saturated (show 1 / 5 ≤ -t - 1 / 2 by linarith)]

lemma trigger_nonneg (t : ℝ) : 0 ≤ trigger.f t :=
  add_nonneg (gate_bounds _).1 (gate_bounds _).1

lemma trigger_large (ht : 13 / 20 ≤ |t|) : 1 / 2 ≤ trigger.f t := by
  have hm : gate (3 / 20) = 1 / 2 := by norm_num [gate, spline, positivePower]
  rw [← hm]
  unfold trigger evenPart plus mirror latch
  dsimp
  rcases le_total 0 t with h | h
  · rw [abs_of_nonneg h] at ht
    exact (gate_monotone (show 3 / 20 ≤ t - 1 / 2 by linarith)).trans
      (le_add_of_nonneg_right (gate_bounds _).1)
  rw [abs_of_nonpos h] at ht
  exact (gate_monotone (show 3 / 20 ≤ -t - 1 / 2 by linarith)).trans
    (le_add_of_nonneg_left (gate_bounds _).1)

lemma gate_convex (ht : t ≤ 3 / 20) : 0 ≤ gateCurvature t := by
  unfold gateCurvature
  apply mul_nonneg (by norm_num)
  generalize h : 40 * t - 4 = u
  have hu : u ≤ 2 := by linarith
  simp only [spline, positivePower, max_eq_right (show u - 2 ≤ 0 by linarith),
    max_eq_right (show u - 3 ≤ 0 by linarith), max_eq_right (show u - 4 ≤ 0 by linarith)]
  have hle : 2 * max (u - 1) 0 ≤ max u 0 := by
    rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    exact max_le (by linarith [le_max_left u 0]) (by simp)
  nlinarith [pow_le_pow_left₀ (by positivity) hle 2]

lemma trigger_convex (ht : |t| ≤ 13 / 20) : 0 ≤ trigger.h t := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  exact add_nonneg (gate_convex (show t - 1 / 2 ≤ 3 / 20 by linarith))
    (gate_convex (show -t - 1 / 2 ≤ 3 / 20 by linarith))

lemma reward_small (ht : |t| ≤ 7 / 10) :
    reward.f t = 2 ^ 40 * t ^ 2 ∧ reward.g t = 2 ^ 41 * t ∧
    reward.h t = 2 ^ 41 ∧ reward.j t = 0 := by
  obtain ⟨hl,hu⟩ := abs_le.mp ht
  norm_num [reward, times, plus, quad, evenPart, mirror, tailPatch, mul, latch,
    gate_flat (show t - 3 / 5 ≤ 1 / 10 by linarith),
    gate_flat (show -t - 3 / 5 ≤ 1 / 10 by linarith)]
  ring_nf

lemma reward_large (ht : 4 / 5 ≤ t) :
    reward.f t = 2 ^ 40 ∧ reward.g t = 0 ∧ reward.h t = 0 ∧ reward.j t = 0 := by
  norm_num [reward, times, plus, quad, evenPart, mirror, tailPatch, mul, latch,
    gate_saturated (show 1 / 5 ≤ t - 3 / 5 by linarith),
    gate_flat (show -t - 3 / 5 ≤ 1 / 10 by linarith)]

lemma reward_abs (t : ℝ) :
    reward.f |t| = reward.f t ∧ |reward.g (|t|)| = |reward.g t| ∧
      reward.h |t| = reward.h t ∧ |reward.j (|t|)| = |reward.j t| := by
  rcases le_total 0 t with h | h
  · simp [abs_of_nonneg h]
  simp [abs_of_nonpos h, reward_symm t]

lemma reward_bound (t : ℝ) : Bounded reward t (2 ^ 73) := by
  suffices h : Bounded reward |t| (2 ^ 73) by simpa only [Bounded, reward_abs t] using h
  by_cases ht : 4 / 5 ≤ |t|
  · norm_num [Bounded, reward_large ht]
  have hp (x : ℝ) (hx : |x| ≤ 2) : Bounded tailPatch x (8 * 2 ^ 24 * 10) :=
    (latch_bound (3 / 5) x).product (quad_bound (by norm_num) (by norm_num) (by norm_num) hx)
  have hu : abs |t| ≤ 2 := by rw [abs_abs]; linarith
  have hq : Bounded (quad 1 0 0) |t| 10 := quad_bound (by norm_num) (by norm_num) (by norm_num) hu
  have hs := hq.sum ((hp |t| hu).sum (hp (-|t|) (by rwa [abs_neg])).reflect)
  unfold reward evenPart
  simp only [Bounded, times, abs_mul, abs_of_pos (show (0 : ℝ) < 2 ^ 40 by positivity)]
  obtain ⟨a,b,c,d⟩ := hs
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma reward_positive (ht : 0 ≤ t) : 0 ≤ reward.f t ∧ 0 ≤ reward.g t := by
  by_cases hh : 4 / 5 ≤ t
  · norm_num [reward_large hh]
  obtain ⟨h0,h1⟩ := gate_bounds (t - 3 / 5)
  have h2 : 0 ≤ -1 * t ^ 2 + 0 * t + 1 := by nlinarith
  have ha := mul_nonneg (gateSlope_nonneg (t - 3 / 5)) h2
  have hb := mul_nonneg (sub_nonneg.mpr h1) ht
  have hc := mul_nonneg h0 h2
  simp only [reward, times, quad, plus, evenPart, mirror, tailPatch, mul, latch,
    gate_flat (show -t - 3 / 5 ≤ 1 / 10 by linarith)]
  constructor
  · nlinarith only [hc, sq_nonneg t]
  · linarith only [ha,hb]

lemma reward_nonneg (t : ℝ) : 0 ≤ reward.f t := by
  rw [← (reward_abs t).1]
  exact (reward_positive (abs_nonneg t)).1

lemma slope_away {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hl : 3 / 5 ≤ t) (hu : t ≤ 7 / 10) :
    t + well.g t - a * reward.g t - trigger.g t * b ≤ -1 / 10 := by
  rw [(well_middle (by linarith : 1 / 2 ≤ t) (by linarith : t ≤ 11 / 10)).1,
    (trigger_pos (by linarith : 0 ≤ t)).2.1]
  linarith [mul_nonneg ha (reward_positive (by linarith : 0 ≤ t)).2,
    mul_nonneg (gateSlope_nonneg (t - 1 / 2)) hb]

lemma trigger_quiet {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : |t + well.g t - a * reward.g t - trigger.g t * b| ≤ 1 / 20) :
    (trigger.f t = 0 ∨ trigger.f t = 1) ∧ trigger.g t = 0 ∧ trigger.h t = 0 ∧ trigger.j t = 0 := by
  by_cases hl : |t| ≤ 3 / 5
  · exact ⟨Or.inl (trigger_off hl).1, (trigger_off hl).2⟩
  by_cases hu : 7 / 10 ≤ |t|
  · exact ⟨Or.inr (trigger_on hu).1, (trigger_on hu).2⟩
  have h := slope_away ha hb (le_of_not_ge hl) (le_of_not_ge hu)
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    linarith [(abs_le.mp hg).1]
  rw [abs_of_nonpos ht, (well_symm t).2.1, (reward_symm t).2.1, (trigger_symm t).2.1] at h
  linarith [(abs_le.mp hg).2]

lemma active_quiet (ht : 0 ≤ t) (hg : |t + well.g t - reward.g t| ≤ 1 / 20) :
    well.j t - reward.j t = 0 := by
  by_cases hl : t ≤ 1 / 10
  · rw [(well_flat (by rwa [abs_of_nonneg ht])).2.2.2,
      (reward_small (by rw [abs_of_nonneg ht]; linarith)).2.2.2, sub_zero]
  by_cases hm : t ≤ 7 / 10
  · rw [(reward_small (by rwa [abs_of_nonneg ht])).2.1] at hg
    linarith [(abs_le.mp hg).1, (abs_le.mp (well_bound t).2.1).2]
  by_cases hu : 4 / 5 ≤ t
  · rw [(reward_large hu).2.1, sub_zero] at hg
    rw [well_quiet ht hg, (reward_large hu).2.2.2, sub_zero]
  linarith [(abs_le.mp hg).1, (well_middle (by linarith : 1 / 2 ≤ t)
    (by linarith : t ≤ 11 / 10)).1, (reward_positive ht).2]

lemma quiet {a : ℝ} (ha : a = 0 ∨ a = 1)
    (hg : |t + well.g t - a * reward.g t| ≤ 1 / 20) :
    well.j t - a * reward.j t = 0 := by
  rcases ha with rfl | rfl
  · simp only [zero_mul, sub_zero] at hg ⊢
    rcases le_total 0 t with ht | ht
    · exact well_quiet ht hg
    have h := well_quiet (neg_nonneg.mpr ht) (by
      rw [(well_symm t).2.1, ← neg_add, abs_neg]
      exact hg)
    rwa [(well_symm t).2.2.2, neg_eq_zero] at h
  simp only [one_mul] at hg ⊢
  rcases le_total 0 t with ht | ht
  · exact active_quiet ht hg
  have h := active_quiet (neg_nonneg.mpr ht) (by
    rw [(well_symm t).2.1, (reward_symm t).2.1, ← neg_add, neg_sub_neg, ← neg_sub, abs_neg]
    exact hg)
  rw [(well_symm t).2.2.2, (reward_symm t).2.2.2] at h
  linarith

end LongTails.Proofs.PointwiseSospLinks
