import Mathlib

noncomputable section

namespace GaussNewton.Lower

open MeasureTheory Set
open scoped NNReal

def clip (t : ℝ) := min (max t 0) 1

lemma clip_lip : LipschitzWith 1 clip :=
  LipschitzWith.id.max_const 0 |>.min_const 1

def smoothPlus (t : ℝ) := ∫ u in (0 : ℝ)..t, clip u

lemma smoothPlus_deriv (t : ℝ) : HasDerivAt smoothPlus (clip t) t := by
  have hc := clip_lip.continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt

lemma smoothPlus_left {t : ℝ} (ht : t ≤ 0) : smoothPlus t = 0 := by
  unfold smoothPlus
  trans ∫ _ in (0 : ℝ)..t, (0 : ℝ)
  swap
  · simp
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_ge ht] at hx
  simp [clip, max_eq_right hx.2]

lemma smoothPlus_mid {t : ℝ} (hl : 0 ≤ t) (hr : t ≤ 1) : smoothPlus t = t ^ 2 / 2 := by
  calc
    _ = ∫ x in (0 : ℝ)..t, x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [uIcc_of_le hl] at hx
      simp [clip, max_eq_left hx.1, min_eq_left (hx.2.trans hr)]
    _ = _ := by rw [integral_id]; ring

lemma smoothPlus_right {t : ℝ} (ht : 1 ≤ t) : smoothPlus t = t - 1 / 2 := by
  have hone := smoothPlus_mid (t := 1) (by norm_num) le_rfl
  have hi : (∫ x in (1 : ℝ)..t, clip x) = t - 1 := by
    calc
      _ = ∫ _ in (1 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le ht] at hx
        exact min_eq_right (hx.1.trans (le_max_left _ _))
      _ = _ := by simp
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (clip_lip.continuous.intervalIntegrable 0 1) (clip_lip.continuous.intervalIntegrable 1 t)
  change ∫ x in (0 : ℝ)..t, clip x = _
  change (∫ x in (0 : ℝ)..1, clip x) = _ at hone
  linarith

lemma smoothPlus_nonneg (t : ℝ) : 0 ≤ smoothPlus t := by
  by_cases hl : t ≤ 0
  · rw [smoothPlus_left hl]
  by_cases hr : t ≤ 1
  · rw [smoothPlus_mid (by linarith) hr]
    positivity
  rw [smoothPlus_right (by linarith)]
  linarith

def ramp (t : ℝ) := smoothPlus (t + 2) - smoothPlus (t - 1)
def gate (t : ℝ) := smoothPlus (2 * t) - smoothPlus (2 * t - 1)
def oddBlock (t : ℝ) := smoothPlus t - smoothPlus (-t)
def rampSlope (t : ℝ) := min 1 (max 0 (2 - |t|))
def gateSlope (t : ℝ) := max 0 (2 - 4 * |t - 1/2|)
def oddSlope (t : ℝ) := min |t| 1

private lemma ramp_clip (t : ℝ) : clip (t+2) - clip (t-1) = rampSlope t := by
  unfold clip rampSlope
  grind [abs_le', abs_of_nonneg, abs_of_nonpos]

private lemma gate_clip (t : ℝ) : 2 * clip (2*t) - 2 * clip (2*t-1) = gateSlope t := by
  unfold clip gateSlope
  grind [abs_of_nonneg, abs_of_nonpos]

private lemma odd_clip (t : ℝ) : clip t + clip (-t) = oddSlope t := by
  unfold clip oddSlope
  grind [abs_of_nonneg, abs_of_nonpos]

lemma ramp_deriv (t : ℝ) : HasDerivAt ramp (rampSlope t) t := by
  rw [← ramp_clip]
  unfold ramp
  simpa [Function.comp_def] using
    ((smoothPlus_deriv (t+2)).comp t ((hasDerivAt_id t).add_const 2)).fun_sub
    ((smoothPlus_deriv (t-1)).comp t ((hasDerivAt_id t).sub_const 1))

lemma gate_deriv (t : ℝ) : HasDerivAt gate (gateSlope t) t := by
  rw [← gate_clip]
  have hd := (hasDerivAt_id t).const_mul 2
  unfold gate
  simpa [Function.comp_def, mul_comm] using
    ((smoothPlus_deriv (2*t)).comp t hd).fun_sub
    ((smoothPlus_deriv (2*t-1)).comp t (hd.sub_const 1))

lemma odd_deriv (t : ℝ) : HasDerivAt oddBlock (oddSlope t) t := by
  rw [← odd_clip]
  unfold oddBlock
  simpa [Function.comp_def] using
    (smoothPlus_deriv t).fun_sub ((smoothPlus_deriv (-t)).comp t (hasDerivAt_neg t))

lemma rampSlope_bounds (t : ℝ) : 0 ≤ rampSlope t ∧ rampSlope t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

lemma gateSlope_bounds (t : ℝ) : 0 ≤ gateSlope t ∧ gateSlope t ≤ min 2 (4 * max t 0) := by
  unfold gateSlope
  grind [abs_of_nonneg, abs_of_nonpos]

lemma oddSlope_bounds (t : ℝ) : 0 ≤ oddSlope t ∧ oddSlope t ≤ 1 :=
  ⟨le_min (abs_nonneg _) zero_le_one, min_le_right _ _⟩

lemma rampSlope_lip (x y : ℝ) : |rampSlope x - rampSlope y| ≤ |x-y| := by
  unfold rampSlope
  grind [abs_of_nonneg, abs_of_nonpos]

lemma gateSlope_lip (x y : ℝ) : |gateSlope x - gateSlope y| ≤ 4 * |x-y| := by
  unfold gateSlope
  grind [abs_of_nonneg, abs_of_nonpos]

lemma oddSlope_lip (x y : ℝ) : |oddSlope x - oddSlope y| ≤ |x-y| := by
  unfold oddSlope
  grind [abs_of_nonneg, abs_of_nonpos]

lemma ramp_plateau {t : ℝ} (ht : 2 ≤ t) : ramp t = 3 := by
  rw [ramp, smoothPlus_right (by linarith), smoothPlus_right (by linarith)]
  ring

lemma ramp_left {t : ℝ} (ht : t ≤ -2) : ramp t = 0 := by
  rw [ramp, smoothPlus_left (by linarith), smoothPlus_left (by linarith), sub_self]

@[simp] lemma ramp_zero : ramp 0 = 3/2 := by
  norm_num [ramp, smoothPlus_right, smoothPlus_left]

lemma gate_plateau {t : ℝ} (ht : 1 ≤ t) : gate t = 1 := by
  rw [gate, smoothPlus_right (by linarith), smoothPlus_right (by linarith)]
  ring

lemma gate_left {t : ℝ} (ht : t ≤ 0) : gate t = 0 := by
  rw [gate, smoothPlus_left (by linarith), smoothPlus_left (by linarith), sub_self]

lemma ramp_mono : Monotone ramp := monotone_of_deriv_nonneg
  (fun t ↦ (ramp_deriv t).differentiableAt)
  (fun t ↦ (ramp_deriv t).deriv ▸ (rampSlope_bounds t).1)

lemma gate_mono : Monotone gate := monotone_of_deriv_nonneg
  (fun t ↦ (gate_deriv t).differentiableAt)
  (fun t ↦ (gate_deriv t).deriv ▸ (gateSlope_bounds t).1)

lemma ramp_bounds (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 3 := by
  constructor
  · rcases le_total t (-2) with h | h
    · simp [ramp_left h]
    · simpa [ramp_left le_rfl] using ramp_mono h
  · rcases le_total 2 t with h | h
    · simp [ramp_plateau h]
    · simpa [ramp_plateau le_rfl] using ramp_mono h

lemma gate_bounds (t : ℝ) : 0 ≤ gate t ∧ gate t ≤ 1 := by
  constructor
  · rcases le_total t 0 with h | h
    · simp [gate_left h]
    · simpa [gate_left le_rfl] using gate_mono h
  · rcases le_total 1 t with h | h
    · simp [gate_plateau h]
    · simpa [gate_plateau le_rfl] using gate_mono h

lemma ramp_integral (t : ℝ) : ramp t = ∫ x in (-2 : ℝ)..t, rampSlope x := by
  have hc : Continuous rampSlope := by unfold rampSlope; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ ramp_deriv x)
    (hc.intervalIntegrable _ _), ramp_left le_rfl, sub_zero]

lemma differentiable_lip {f d : ℝ → ℝ} {K : ℝ≥0} (hd : ∀ x, HasDerivAt f (d x) x)
    (hb : ∀ x, |d x| ≤ K) (x y : ℝ) : |f x-f y| ≤ K * |x-y| := by
  have hl := lipschitzWith_of_nnnorm_deriv_le (C := K) (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ by rw [(hd t).deriv]; exact_mod_cast hb t)
  simpa [Real.dist_eq] using hl.dist_le_mul x y

lemma ramp_lip (x y : ℝ) : |ramp x - ramp y| ≤ |x-y| := by
  simpa using differentiable_lip (K := 1) ramp_deriv
    (fun t ↦ by simpa [abs_of_nonneg (rampSlope_bounds t).1] using (rampSlope_bounds t).2) x y

lemma gate_lip (x y : ℝ) : |gate x - gate y| ≤ 2 * |x-y| := by
  simpa using differentiable_lip (K := 2) gate_deriv
    (fun t ↦ by
      rw [abs_of_nonneg (gateSlope_bounds t).1]
      exact (gateSlope_bounds t).2.trans (min_le_left _ _)) x y

lemma odd_lip (x y : ℝ) : |oddBlock x - oddBlock y| ≤ |x-y| := by
  simpa using differentiable_lip (K := 1) odd_deriv
    (fun t ↦ by simpa [abs_of_nonneg (oddSlope_bounds t).1] using (oddSlope_bounds t).2) x y

lemma gate_lower_piece {t : ℝ} (hl : 0 ≤ t) (hr : t ≤ 1/2) : gate t = 2*t^2 := by
  rw [gate, smoothPlus_mid (by linarith) (by linarith), smoothPlus_left (by linarith)]
  ring

lemma gate_upper_piece {t : ℝ} (hl : 1/2 ≤ t) (hr : t ≤ 1) : gate t = 1-2*(1-t)^2 := by
  rw [gate, smoothPlus_right (by linarith), smoothPlus_mid (by linarith) (by linarith)]
  ring

lemma oddBlock_mid {t : ℝ} (h : |t| ≤ 1) : oddBlock t = t*|t|/2 := by
  obtain ⟨hl,hr⟩ := abs_le.mp h
  rcases le_total 0 t with ht | ht
  · rw [oddBlock, smoothPlus_mid ht hr, smoothPlus_left (by linarith), abs_of_nonneg ht]
    ring
  · rw [oddBlock, smoothPlus_left ht, smoothPlus_mid (by linarith) (by linarith), abs_of_nonpos ht]
    ring

lemma oddBlock_positive {t : ℝ} (h : 1 ≤ t) : oddBlock t = t-1/2 := by
  simp [oddBlock, smoothPlus_right h, smoothPlus_left (by linarith : -t ≤ 0)]

lemma oddBlock_negative {t : ℝ} (h : t ≤ -1) : oddBlock t = t+1/2 := by
  rw [oddBlock, smoothPlus_left (by linarith), smoothPlus_right (by linarith)]
  ring

lemma rampSlope_even (t : ℝ) : rampSlope (-t) = rampSlope t := by simp [rampSlope]

end GaussNewton.Lower
