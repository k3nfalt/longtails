import LongTails.Proofs.RelativeHessianGate

namespace LongTails.Proofs.SaddleProfiles

open RelativeHessianGate

noncomputable section

def switch (x : ℝ) := gate x + gate (-x)
def switch₁ (x : ℝ) := gateSlope x - gateSlope (-x)
def switch₂ (x : ℝ) := gateCurvature x + gateCurvature (-x)
def switch₃ (x : ℝ) := gateThird x - gateThird (-x)

def tilt (x : ℝ) := 3 / 25 + x / 40
def rise (x : ℝ) := 256 * gate (tilt x)
def rise₁ (x : ℝ) := 256 / 40 * gateSlope (tilt x)
def rise₂ (x : ℝ) := 256 / 40 ^ 2 * gateCurvature (tilt x)
def rise₃ (x : ℝ) := 256 / 40 ^ 3 * gateThird (tilt x)

lemma switch_smooth : ContDiff ℝ 3 switch :=
  gate_contDiff.add (gate_contDiff.comp contDiff_id.neg)

lemma rise_smooth : ContDiff ℝ 3 rise :=
  contDiff_const.mul (gate_contDiff.comp (show ContDiff ℝ 3 tilt by unfold tilt; fun_prop))

lemma switch_first (x : ℝ) : HasDerivAt switch (switch₁ x) x := by
  simpa [switch, switch₁, sub_eq_add_neg, Function.comp_def] using!
    (gate_hasDerivAt x).add ((gate_hasDerivAt (-x)).comp x (hasDerivAt_id x).neg)

lemma switch_second (x : ℝ) : HasDerivAt switch₁ (switch₂ x) x := by
  simpa [switch₁, switch₂, Function.comp_def] using!
    (gateSlope_hasDerivAt x).sub ((gateSlope_hasDerivAt (-x)).comp x (hasDerivAt_id x).neg)

lemma switch_third (x : ℝ) : HasDerivAt switch₂ (switch₃ x) x := by
  simpa [switch₂, switch₃, sub_eq_add_neg, Function.comp_def] using!
    (gateCurvature_hasDerivAt x).add ((gateCurvature_hasDerivAt (-x)).comp x (hasDerivAt_id x).neg)

lemma tilt_deriv (x : ℝ) : HasDerivAt tilt (1 / 40) x :=
  ((hasDerivAt_id x).div_const 40).const_add (3 / 25)

lemma rise_first (x : ℝ) : HasDerivAt rise (rise₁ x) x := by
  convert ((gate_hasDerivAt (tilt x)).comp x (tilt_deriv x)).const_mul 256 using 1
  · rfl
  · unfold rise₁
    ring

lemma rise_second (x : ℝ) : HasDerivAt rise₁ (rise₂ x) x := by
  convert ((gateSlope_hasDerivAt (tilt x)).comp x (tilt_deriv x)).const_mul (256 / 40) using 1
  · rfl
  · unfold rise₂
    ring

lemma rise_third (x : ℝ) : HasDerivAt rise₂ (rise₃ x) x := by
  convert ((gateCurvature_hasDerivAt (tilt x)).comp x (tilt_deriv x)).const_mul (256 / 40 ^ 2) using 1
  · rfl
  · unfold rise₃
    ring

lemma switch_bounds (x : ℝ) : 0 ≤ switch x ∧ switch x ≤ 2 ∧
    |switch₁ x| ≤ 2 ^ 25 ∧ |switch₂ x| ≤ 2 ^ 25 ∧ |switch₃ x| ≤ 2 ^ 25 := by
  obtain ⟨h₁, h₂, h₃⟩ := gate_jet_bounds x
  obtain ⟨k₁, k₂, k₃⟩ := gate_jet_bounds (-x)
  obtain ⟨ha, hb⟩ := gate_bounds x
  obtain ⟨hc, hd⟩ := gate_bounds (-x)
  unfold switch switch₁ switch₂ switch₃
  simp only [abs_le] at *
  constructor
  · linarith
  constructor
  · linarith
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma rise_bounds (x : ℝ) : 0 ≤ rise x ∧ rise x ≤ 256 ∧
    |rise₁ x| ≤ 2 ^ 32 ∧ |rise₂ x| ≤ 2 ^ 32 ∧ |rise₃ x| ≤ 2 ^ 32 := by
  obtain ⟨h₁, h₂, h₃⟩ := gate_jet_bounds (tilt x)
  obtain ⟨ha, hb⟩ := gate_bounds (tilt x)
  unfold rise rise₁ rise₂ rise₃
  simp only [abs_le] at *
  exact ⟨by linarith, by linarith, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

lemma switch_off {x : ℝ} (h : |x| ≤ 1 / 10) : switch x = 0 := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  simp [switch, (gate_flat hr).1, (gate_flat (show -x ≤ 1 / 10 by linarith)).1]

lemma switch_on {x : ℝ} (h : 3 / 20 ≤ |x|) : 1 / 2 ≤ switch x := by
  have he : gate (3 / 20) = 1 / 2 := by norm_num [gate, spline, positivePower]
  have hm := gate_monotone h
  rw [he] at hm
  unfold switch
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at hm
    linarith [(gate_bounds (-x)).1]
  · rw [abs_of_nonpos hx] at hm
    linarith [(gate_bounds x).1]

lemma convex_gate {x : ℝ} (hx : x ≤ 3 / 20) : 0 ≤ gateCurvature x := by
  let t := 40 * x - 4
  have h : t ≤ 2 := by unfold t; linarith
  change 0 ≤ 800 * spline 2 t
  apply mul_nonneg (by norm_num)
  by_cases hn : t ≤ 0
  · rw [spline_zero (by norm_num : 2 ≠ 0) hn]
  have ht : 0 ≤ t := le_of_not_ge hn
  simp only [spline, positivePower, max_eq_left ht, max_eq_right (show t - 2 ≤ 0 by linarith),
    max_eq_right (show t - 3 ≤ 0 by linarith), max_eq_right (show t - 4 ≤ 0 by linarith)]
  rcases le_total t 1 with hu | hu
  · rw [max_eq_right (show t - 1 ≤ 0 by linarith)]
    nlinarith
  · rw [max_eq_left (show 0 ≤ t - 1 by linarith)]
    nlinarith [mul_nonneg (show 0 ≤ 2 - t by linarith) (show 0 ≤ 3 * t - 2 by linarith)]

lemma switch_curvature {x : ℝ} (h : |x| ≤ 3 / 20) : 0 ≤ switch₂ x :=
  add_nonneg (convex_gate ((le_abs_self x).trans h)) (convex_gate ((neg_le_abs x).trans h))

lemma rise_curvature {x : ℝ} (h : |x| ≤ 3 / 20) : 48 ≤ rise₂ x := by
  obtain ⟨hl, hr⟩ := abs_le.mp h
  let t := 40 * tilt x - 4
  have ht : 13 / 20 ≤ t := by unfold t tilt; linarith
  have ht' : t ≤ 1 := by unfold t tilt; linarith
  change 48 ≤ 256 / 40 ^ 2 * (800 * spline 2 t)
  simp only [spline, positivePower, max_eq_left (show 0 ≤ t by linarith),
    max_eq_right (show t - 1 ≤ 0 by linarith), max_eq_right (show t - 2 ≤ 0 by linarith),
    max_eq_right (show t - 3 ≤ 0 by linarith), max_eq_right (show t - 4 ≤ 0 by linarith)]
  nlinarith

lemma plateau {x : ℝ} (h : 4 ≤ |x|) :
    switch x = 1 ∧ rise x = if 0 < x then 256 else 0 := by
  rcases lt_or_ge 0 x with hx | hx
  · rw [abs_of_pos hx] at h
    simp [switch, rise, hx, (gate_saturated (show 1 / 5 ≤ x by linarith)).1,
      (gate_flat (show -x ≤ 1 / 10 by linarith)).1,
      (gate_saturated (show 1 / 5 ≤ tilt x by unfold tilt; linarith)).1]
  · rw [abs_of_nonpos hx] at h
    simp [switch, rise, not_lt.mpr hx, (gate_saturated (show 1 / 5 ≤ -x by linarith)).1,
      (gate_flat (show x ≤ 1 / 10 by linarith)).1,
      (gate_flat (show tilt x ≤ 1 / 10 by unfold tilt; linarith)).1]

end

end LongTails.Proofs.SaddleProfiles
