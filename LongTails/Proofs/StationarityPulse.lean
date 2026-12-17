import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

noncomputable section

open MeasureTheory

namespace LongTails.Proofs.StationarityPulse

def pulse (m x : ℝ) : ℝ := max 0 (1 - 2 * m * |Int.fract x - 1 / 2|)

lemma pulse_nonneg (m x : ℝ) : 0 ≤ pulse m x := le_max_left _ _

lemma pulse_le {m : ℝ} (hm : 1 ≤ m) (x : ℝ) : pulse m x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (mul_nonneg (by linarith) (abs_nonneg _)))

lemma pulse_periodic (m : ℝ) : Function.Periodic (pulse m) 1 := by
  intro x
  simp only [pulse, Int.fract_add_one]

lemma pulse_wrap {m : ℝ} (hm : 1 ≤ m) (x : ℝ) :
    pulse m x ≤ 2 * m * Int.fract x ∧ pulse m x ≤ 2 * m * (1 - Int.fract x) := by
  have h : 0 ≤ 2 * m := by linarith
  have hx := Int.fract_nonneg x
  have hy := Int.fract_lt_one x
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (Int.fract x - 1 / 2)) h
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs (Int.fract x - 1 / 2)) h
  exact ⟨max_le (mul_nonneg h hx) (by linarith),
    max_le (mul_nonneg h (by linarith)) (by linarith)⟩

lemma pulse_sub {m : ℝ} (hm : 1 ≤ m) (x y : ℝ) :
    pulse m x - pulse m y ≤ 2 * m * |x - y| := by
  have h : 0 ≤ 2 * m := by linarith
  have hx := pulse_wrap hm x
  have hy := pulse_nonneg m y
  rcases lt_trichotomy ⌊x⌋ ⌊y⌋ with hxy|hxy|hxy
  · have hfl : (⌊x⌋ : ℝ) + 1 ≤ ⌊y⌋ := by exact_mod_cast Int.add_one_le_of_lt hxy
    refine (sub_le_self _ hy).trans (hx.2.trans (mul_le_mul_of_nonneg_left ?_ h))
    unfold Int.fract
    linarith [Int.floor_le y, neg_le_abs (x - y)]
  · rw [sub_le_iff_le_add]
    apply max_le (add_nonneg (mul_nonneg h (abs_nonneg _)) hy)
    have he : Int.fract y - 1 / 2 - (Int.fract x - 1 / 2) = y - x := by
      unfold Int.fract
      rw [hxy]
      ring
    have ha := abs_sub_abs_le_abs_sub (Int.fract y - 1 / 2) (Int.fract x - 1 / 2)
    rw [he, abs_sub_comm y x] at ha
    have hb : 1 - 2 * m * |Int.fract y - 1 / 2| ≤ pulse m y := le_max_right _ _
    linarith [mul_le_mul_of_nonneg_left ha h]
  · have hfl : (⌊y⌋ : ℝ) + 1 ≤ ⌊x⌋ := by exact_mod_cast Int.add_one_le_of_lt hxy
    refine (sub_le_self _ hy).trans (hx.1.trans (mul_le_mul_of_nonneg_left ?_ h))
    unfold Int.fract
    linarith [Int.lt_floor_add_one y, le_abs_self (x - y)]

lemma pulse_lip {m : ℝ} (hm : 1 ≤ m) (x y : ℝ) :
    |pulse m x - pulse m y| ≤ 2 * m * |x - y| := by
  have h := pulse_sub hm y x
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, pulse_sub hm x y⟩

lemma pulse_continuous {m : ℝ} (hm : 1 ≤ m) : Continuous (pulse m) := by
  apply LipschitzWith.continuous (K := ⟨2 * m, by linarith⟩)
  exact LipschitzWith.of_dist_le_mul fun x y => by
    rw [Real.dist_eq, Real.dist_eq]
    exact pulse_lip hm x y

def signal {M : ℕ} (i : Fin M) (x : ℝ) : ℝ := pulse M (x - (i.val : ℝ) / M)

lemma signal_unique {M : ℕ} (i j : Fin M) (x : ℝ)
    (hi : signal i x ≠ 0) (hj : signal j x ≠ 0) : i = j := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (by intro h; have := i.isLt; omega)
  let k (a : Fin M) := ⌊x - (a.val : ℝ) / M⌋
  have bound (a : Fin M) (ha : signal a x ≠ 0) :
      |2 * (M : ℝ) * (x - 1 / 2) - 2 * ((a.val : ℝ) + M * (k a : ℝ))| < 1 := by
    have hp : 0 < 1 - 2 * M * |Int.fract (x - (a.val : ℝ) / M) - 1 / 2| := by
      by_contra! h
      exact ha (max_eq_left h)
    rw [show 2 * (M : ℝ) * (x - 1 / 2) - 2 * ((a.val : ℝ) + M * (k a : ℝ)) =
      2 * M * (Int.fract (x - (a.val : ℝ) / M) - 1 / 2) by
        unfold k Int.fract
        field_simp
        ring, abs_mul, abs_of_pos (show 0 < 2 * (M : ℝ) by positivity)]
    linarith
  obtain ⟨hi₁, hi₂⟩ := abs_lt.mp (bound i hi)
  obtain ⟨hj₁, hj₂⟩ := abs_lt.mp (bound j hj)
  have h₁ : (i.val : ℤ) + M * k i < (j.val : ℤ) + M * k j + 1 := by
    have : (i.val : ℝ) + M * (k i : ℝ) < (j.val : ℝ) + M * (k j : ℝ) + 1 := by linarith
    exact_mod_cast this
  have h₂ : (j.val : ℤ) + M * k j < (i.val : ℤ) + M * k i + 1 := by
    have : (j.val : ℝ) + M * (k j : ℝ) < (i.val : ℝ) + M * (k i : ℝ) + 1 := by linarith
    exact_mod_cast this
  have he : (i.val : ℤ) + M * k i = (j.val : ℤ) + M * k j := by omega
  have hh := congrArg (fun z : ℤ => z % M) he
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega : 0 ≤ (i.val : ℤ))
    (by omega : (i.val : ℤ) < M), Int.emod_eq_of_lt (by omega : 0 ≤ (j.val : ℤ))
    (by omega : (j.val : ℤ) < M)] at hh
  omega

def mass (m : ℝ) := ∫ x in (0 : ℝ)..1, pulse m x

lemma mass_lower {m : ℝ} (hm : 1 ≤ m) : 1 / (4 * m) ≤ mass m := by
  have hm0 : 0 < m := by linarith
  let r := 1 / (4 * m)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 / 4 := by unfold r; gcongr; linarith
  have hab : 1 / 2 - r ≤ 1 / 2 + r := by linarith
  have hc := pulse_continuous hm
  calc
    _ = ∫ _ in (1 / 2 - r)..(1 / 2 + r), (1 / 2 : ℝ) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; unfold r; ring
    _ ≤ ∫ x in (1 / 2 - r)..(1 / 2 + r), pulse m x := by
      apply intervalIntegral.integral_mono_on hab intervalIntegrable_const
        (hc.intervalIntegrable _ _)
      intro x hx
      obtain ⟨ha, hb⟩ := hx
      apply le_trans _ (le_max_right _ _)
      rw [Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
      have ha' : |x - 1 / 2| ≤ r := abs_le.mpr ⟨by linarith, by linarith⟩
      have he : 2 * m * r = 1 / 2 := by unfold r; field_simp; norm_num
      linarith [mul_le_mul_of_nonneg_left ha' (show 0 ≤ 2 * m by linarith)]
    _ ≤ mass m := intervalIntegral.integral_mono_interval (by linarith) hab (by linarith)
      (Filter.Eventually.of_forall (pulse_nonneg m)) (hc.intervalIntegrable _ _)

lemma mass_upper {m : ℝ} (hm : 1 ≤ m) : mass m ≤ 1 / m := by
  have hm0 : 0 < m := by linarith
  let r := 1 / (2 * m)
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 / 2 := by unfold r; gcongr; linarith
  have hc := pulse_continuous hm
  have hz (x : ℝ) (hx : 0 ≤ x) (hx' : x < 1) (ha : r ≤ |x - 1 / 2|) : pulse m x = 0 := by
    unfold pulse
    rw [Int.fract_eq_self.mpr ⟨hx, hx'⟩]
    have he : 2 * m * r = 1 := by unfold r; field_simp
    exact max_eq_left (by linarith [mul_le_mul_of_nonneg_left ha (show 0 ≤ 2 * m by linarith)])
  have hl : (∫ x in (0 : ℝ)..(1 / 2 - r), pulse m x) = 0 := by
    suffices (∫ x in (0 : ℝ)..(1 / 2 - r), pulse m x) =
        ∫ _ in (0 : ℝ)..(1 / 2 - r), (0 : ℝ) by simpa using this
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro x hx
    exact hz x hx.1.le (by linarith [hx.2]) (by linarith [hx.2, neg_le_abs (x - 1 / 2)])
  have hu : (∫ x in (1 / 2 + r)..1, pulse m x) = 0 := by
    suffices (∫ x in (1 / 2 + r)..1, pulse m x) =
        ∫ _ in (1 / 2 + r)..1, (0 : ℝ) by simpa using this
    apply intervalIntegral.integral_congr_Ioo_of_le (by linarith)
    intro x hx
    exact hz x (by linarith [hx.1]) hx.2 (by linarith [hx.1, le_abs_self (x - 1 / 2)])
  unfold mass
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 2 - r))
    (hc.intervalIntegrable _ 1), hl, zero_add,
    ← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ (1 / 2 + r))
      (hc.intervalIntegrable _ 1), hu, add_zero]
  refine (intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
    (g := fun _ => (1 : ℝ)) intervalIntegrable_const (fun x _ => pulse_le hm x)).trans ?_
  rw [intervalIntegral.integral_const, smul_eq_mul]
  unfold r
  exact le_of_eq (by ring)

def primitive (m x : ℝ) := x * mass m - ∫ t in (0 : ℝ)..x, pulse m t

lemma primitive_deriv {m : ℝ} (hm : 1 ≤ m) (x : ℝ) :
    HasDerivAt (primitive m) (mass m - pulse m x) x := by
  have hc := pulse_continuous hm
  have h := ((hasDerivAt_id' x).mul_const (mass m)).sub
    (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 x)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt)
  rw [one_mul] at h
  exact h

lemma primitive_periodic {m : ℝ} (hm : 1 ≤ m) : Function.Periodic (primitive m) 1 := by
  intro x
  unfold primitive
  rw [(pulse_periodic m).intervalIntegral_add_eq_add 0 x
    (fun a b => (pulse_continuous hm).intervalIntegrable a b), zero_add]
  unfold mass
  ring

lemma primitive_bound {m : ℝ} (hm : 1 ≤ m) (x : ℝ) : |primitive m x| ≤ 1 / m := by
  have he : primitive m (Int.fract x) = primitive m x := by
    simpa [Int.fract, sub_eq_add_neg] using ((primitive_periodic hm).zsmul (-⌊x⌋)) x
  rw [← he]
  have hx := Int.fract_nonneg x
  have hx' := (Int.fract_lt_one x).le
  have hi := intervalIntegral.integral_nonneg_of_forall (μ := volume) hx (pulse_nonneg m)
  have hu : (∫ t in (0 : ℝ)..Int.fract x, pulse m t) ≤ mass m :=
    intervalIntegral.integral_mono_interval le_rfl hx hx'
      (Filter.Eventually.of_forall (pulse_nonneg m)) ((pulse_continuous hm).intervalIntegrable _ _)
  have h0 := hi.trans hu
  unfold primitive
  exact abs_le.mpr ⟨by linarith [mul_nonneg hx h0, mass_upper hm],
    by linarith [mul_le_mul_of_nonneg_right hx' h0, mass_upper hm]⟩

end LongTails.Proofs.StationarityPulse
