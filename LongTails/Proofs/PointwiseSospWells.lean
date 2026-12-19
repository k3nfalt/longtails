import LongTails.Proofs.PointwiseSospProfiles

namespace LongTails.Proofs.PointwiseSospWells

open RelativeHessianGate PointwiseSospProfiles

variable {t : ℝ}

lemma well_flat (ht : |t| ≤ 1 / 10) :
    well.f t = 0 ∧ well.g t = 0 ∧ well.h t = 0 ∧ well.j t = 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  simp only [well, evenPart, first, second, last, plus, mul, mirror, latch, sub_zero,
    gate_flat hu, gate_flat (show -t ≤ 1 / 10 by linarith),
    gate_flat (show t - 3 / 10 ≤ 1 / 10 by linarith),
    gate_flat (show -t - 3 / 10 ≤ 1 / 10 by linarith),
    gate_flat (show t - 1 ≤ 1 / 10 by linarith),
    gate_flat (show -t - 1 ≤ 1 / 10 by linarith)]
  norm_num

lemma well_pos (ht : 0 ≤ t) :
    well.g t = first.g t + second.g t + last.g t ∧
    well.j t = first.j t + second.j t + last.j t := by
  have hn : (plus (plus first second) last).g (-t) = 0 ∧
      (plus (plus first second) last).j (-t) = 0 := by
    simp only [first, second, last, plus, mul, latch, sub_zero,
      gate_flat (show -t ≤ 1 / 10 by linarith),
      gate_flat (show -t - 3 / 10 ≤ 1 / 10 by linarith),
      gate_flat (show -t - 1 ≤ 1 / 10 by linarith)]
    norm_num
  unfold well evenPart
  change (_ + -((plus (plus first second) last).g (-t))) = _ ∧
    (_ + -((plus (plus first second) last).j (-t))) = _
  rw [hn.1, hn.2, neg_zero, add_zero, add_zero]
  exact ⟨rfl, rfl⟩

lemma well_out (ht : 6 / 5 ≤ t) :
    well.f t = 0 ∧ well.g t = 0 ∧ well.h t = 0 ∧ well.j t = 0 := by
  simp only [well, evenPart, first, second, last, plus, mul, mirror, latch, quad, sub_zero,
    gate_saturated (show 1 / 5 ≤ t by linarith),
    gate_saturated (show 1 / 5 ≤ t - 3 / 10 by linarith),
    gate_saturated (show 1 / 5 ≤ t - 1 by linarith),
    gate_flat (show -t ≤ 1 / 10 by linarith),
    gate_flat (show -t - 3 / 10 ≤ 1 / 10 by linarith),
    gate_flat (show -t - 1 ≤ 1 / 10 by linarith)]
  norm_num
  ring_nf
  norm_num

lemma well_bound (t : ℝ) : Bounded well t (2 ^ 33) := by
  by_cases h : |t| ≤ 2
  · exact ((well_pos_bound h).sum (well_pos_bound (show |-t| ≤ 2 by rwa [abs_neg])).reflect).weaken
      (by norm_num)
  rcases lt_or_gt_of_ne (show t ≠ 0 by intro he; simp [he] at h) with ht | ht
  · rw [abs_of_neg ht] at h
    obtain ⟨a,b,c,d⟩ := well_symm t
    obtain ⟨e,f,g,i⟩ := well_out (show 6 / 5 ≤ -t by linarith)
    rw [a] at e
    rw [b, neg_eq_zero] at f
    rw [c] at g
    rw [d, neg_eq_zero] at i
    norm_num [Bounded, e, f, g, i]
  rw [abs_of_pos ht] at h
  norm_num [Bounded, well_out (show 6 / 5 ≤ t by linarith)]

lemma first_on (ht : 1 / 5 ≤ t) :
    first.g t = 3 / 10 - 2 * t ∧ first.j t = 0 := by
  norm_num [first, mul, latch, quad, gate_saturated ht]
  ring

lemma second_off (ht : t ≤ 2 / 5) :
    second.g t = 0 ∧ second.j t = 0 := by
  norm_num [second, mul, latch, gate_flat (show t - 3 / 10 ≤ 1 / 10 by linarith)]

lemma second_on (ht : 1 / 2 ≤ t) :
    second.g t = 2 * t - 13 / 10 ∧ second.j t = 0 := by
  norm_num [second, mul, latch, quad, gate_saturated (show 1 / 5 ≤ t - 3 / 10 by linarith)]
  ring

lemma last_off (ht : t ≤ 11 / 10) :
    last.g t = 0 ∧ last.j t = 0 := by
  norm_num [last, mul, latch, gate_flat (show t - 1 ≤ 1 / 10 by linarith)]

lemma well_middle (hl : 1 / 2 ≤ t) (hu : t ≤ 11 / 10) :
    t + well.g t = t - 1 ∧ well.j t = 0 := by
  rw [(well_pos (by linarith : 0 ≤ t)).1, (well_pos (by linarith : 0 ≤ t)).2,
    (first_on (by linarith : 1 / 5 ≤ t)).1, (first_on (by linarith : 1 / 5 ≤ t)).2,
    (second_on hl).1, (second_on hl).2, (last_off hu).1, (last_off hu).2]
  constructor <;> ring

lemma well_rise (hl : 1 / 10 ≤ t) (hu : t ≤ 1 / 5) : 1 / 10 ≤ t + well.g t := by
  rw [(well_pos (by linarith : 0 ≤ t)).1, (second_off (by linarith : t ≤ 2 / 5)).1,
    (last_off (by linarith : t ≤ 11 / 10)).1]
  have hq : 0 ≤ -1 * t ^ 2 + 3 / 10 * t + 191 / 200 := by
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hu)]
  have a := mul_nonneg (gateSlope_nonneg t) hq
  have b := mul_nonneg (gate_bounds t).1 (sub_nonneg.mpr hu)
  have c := mul_nonneg (sub_nonneg.mpr (gate_bounds t).2) (sub_nonneg.mpr hl)
  simp only [first, mul, latch, quad, sub_zero]
  linarith only [a,b,c]

lemma well_fall (hl : 2 / 5 ≤ t) (hu : t ≤ 1 / 2) : t + well.g t ≤ -1 / 10 := by
  rw [(well_pos (by linarith : 0 ≤ t)).1, (first_on (by linarith : 1 / 5 ≤ t)).1,
    (last_off (by linarith : t ≤ 11 / 10)).1]
  have hq : t ^ 2 + -13 / 10 * t + -91 / 200 ≤ 0 := by
    nlinarith [mul_nonneg (show 0 ≤ t by linarith) (sub_nonneg.mpr hu)]
  have a := mul_nonpos_of_nonneg_of_nonpos (gateSlope_nonneg (t - 3 / 10)) hq
  have b := mul_nonpos_of_nonneg_of_nonpos (gate_bounds (t - 3 / 10)).1
    (show 2 * t - 13 / 10 ≤ 0 by linarith)
  simp only [second, mul, latch, quad]
  linarith only [a,b,hl]

lemma well_end (hl : 11 / 10 ≤ t) : 1 / 10 ≤ t + well.g t := by
  rw [(well_pos (by linarith : 0 ≤ t)).1, (first_on (by linarith : 1 / 5 ≤ t)).1,
    (second_on (by linarith : 1 / 2 ≤ t)).1]
  have hq := mul_nonneg (gateSlope_nonneg (t - 1)) (show 0 ≤ t + -1 / 2 by linarith)
  simp only [last, mul, latch, quad]
  linarith only [hq, hl, (gate_bounds (t - 1)).1]

lemma well_quiet (ht : 0 ≤ t) (hg : |t + well.g t| ≤ 1 / 20) : well.j t = 0 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hg
  by_cases ha : t ≤ 1 / 10
  · exact (well_flat (by rwa [abs_of_nonneg ht])).2.2.2
  by_cases hb : t ≤ 1 / 5
  · linarith [well_rise (le_of_not_ge ha) hb]
  by_cases hc : t ≤ 2 / 5
  · rw [(well_pos ht).2, (first_on (le_of_not_ge hb)).2, (second_off hc).2,
      (last_off (by linarith : t ≤ 11 / 10)).2]
    norm_num
  by_cases hd : t ≤ 1 / 2
  · linarith [well_fall (le_of_not_ge hc) hd]
  by_cases he : t ≤ 11 / 10
  · exact (well_middle (le_of_not_ge hd) he).2
  linarith [well_end (le_of_not_ge he)]

end LongTails.Proofs.PointwiseSospWells
