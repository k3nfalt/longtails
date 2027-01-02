import Mathlib.Tactic

noncomputable section

namespace LongTails.Proofs.SignedClock

def clip (y : ℝ) : ℝ := max (-1) (min 1 y)

def speed (y : ℝ) : ℝ := (2 - clip y)⁻¹

def bend (y : ℝ) : ℝ := y * clip y - clip y ^ 2 / 2

def reading (z y : ℝ) : ℝ := z - 2 * y + bend y

lemma clip_range (y : ℝ) : -1 ≤ clip y ∧ clip y ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clip_eq {y : ℝ} (hy : |y| ≤ 1) : clip y = y := by
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  rw [clip, min_eq_right hu, max_eq_right hl]

lemma speed_range (y : ℝ) : 1 / 3 ≤ speed y ∧ speed y ≤ 1 := by
  have hc := clip_range y
  have h : 0 < 2 - clip y := by linarith
  rw [speed, ← one_div]
  constructor
  · exact one_div_le_one_div_of_le h (by linarith)
  · exact (div_le_iff₀ h).mpr (by linarith)

lemma speed_cancel (y : ℝ) : (2 - clip y) * speed y = 1 := by
  have hc := clip_range y
  exact mul_inv_cancel₀ (by linarith)

lemma support (y u : ℝ) (hu : |u| ≤ 1) : u * y - u ^ 2 / 2 ≤ bend y := by
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  unfold bend clip
  rcases le_total y (-1) with hy | hy
  · rw [min_eq_right (by linarith : y ≤ 1), max_eq_left hy]
    nlinarith [sq_nonneg (u + 1)]
  rcases le_total y 1 with h | h
  · rw [min_eq_right h, max_eq_right hy]
    nlinarith [sq_nonneg (y - u)]
  rw [min_eq_left h, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
  nlinarith [sq_nonneg (1 - u)]

lemma read_tangent (z y z' y' : ℝ) :
    reading z y + (z' - z) - (2 - clip y) * (y' - y) ≤ reading z' y' := by
  have h := support y' (clip y) (abs_le.mpr (clip_range y))
  unfold reading
  rw [show bend y = y * clip y - clip y ^ 2 / 2 from rfl]
  linarith

lemma no_reversal (z y a b : ℝ) :
    reading z y - 10 * |b| ≤
      reading (z - a - b) (y - a * speed y + b * (2 - clip y)) := by
  refine le_trans ?_ (read_tangent z y _ _)
  have hc := clip_range y
  have hs : (2 - clip y) ^ 2 ≤ 9 := by nlinarith
  have hb : (1 + (2 - clip y) ^ 2) * b ≤ 10 * |b| :=
    (mul_le_mul_of_nonneg_left (le_abs_self b) (by positivity : 0 ≤ 1 + (2 - clip y) ^ 2)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg b))
  linarith [congrArg (fun x : ℝ => a * x) (speed_cancel y)]

lemma register (z y a r : ℝ) (hy : |y| ≤ 1 / 2) (hr : 0 ≤ r)
    (hu : r ≤ 1 / 2) (ha : r ≤ |a|) :
    reading z y + r ^ 2 / 18 ≤ reading (z - a) (y - a * speed y) := by
  have hcy := clip_eq (show |y| ≤ 1 by linarith)
  have eq := speed_cancel y
  rw [hcy] at eq
  have hy' := abs_le.mp hy
  have h := (speed_range y).1
  unfold reading
  rw [show bend y = y * y - y ^ 2 / 2 by simp only [bend, hcy]]
  rcases le_total 0 a with hp | hp
  · rw [abs_of_nonneg hp] at ha
    have hs := support (y - a * speed y) (y - r / 3) (abs_le.mpr (by constructor <;> linarith))
    have ht := mul_le_mul_of_nonneg_left (mul_le_mul ha h (by norm_num) hp) hr
    linarith [congrArg (fun x : ℝ => a * x) eq]
  rw [abs_of_nonpos hp] at ha
  have hs := support (y - a * speed y) (y + r / 3) (abs_le.mpr (by constructor <;> linarith))
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul ha h (by norm_num) (by linarith)) hr
  linarith [congrArg (fun x : ℝ => a * x) eq]

def energy (z y : ℝ) : ℝ :=
  z + speed y * (y - clip y) + Real.log 2 - Real.log (2 - clip y)

lemma clip_mono : Monotone clip :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

lemma clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x - y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x (le_of_not_ge h)
  rw [abs_of_nonpos (sub_nonpos.mpr (clip_mono h)), abs_of_nonpos (sub_nonpos.mpr h)]
  unfold clip
  simp only [min_def, max_def]
  split_ifs <;> linarith

lemma speed_lip (x y : ℝ) : |speed x - speed y| ≤ |x - y| := by
  have hx := speed_cancel x
  have hy := speed_cancel y
  have ex : speed x - speed y = speed x * speed y * (clip x - clip y) := by
    linear_combination speed y * hx - speed x * hy
  have h1 := speed_range x
  have h2 := speed_range y
  rw [ex, abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ speed x by linarith),
    abs_of_nonneg (show 0 ≤ speed y by linarith)]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_left (by linarith : 0 ≤ speed y) h1.2).trans h2.2)).trans (clip_lip x y)

lemma energy_tangent (z y z' y' : ℝ) :
    energy z y + (z' - z) + speed y * (y' - y) ≤ energy z' y' := by
  have h := clip_range y
  have h' := clip_range y'
  have hu : 0 < 2 - clip y := by linarith
  have hv : 0 < 2 - clip y' := by linarith
  have hl := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne', div_eq_mul_inv, ← show speed y = (2 - clip y)⁻¹ from rfl] at hl
  have hc : 0 ≤ (speed y' - speed y) * (y' - clip y') := by
    rcases le_total y' (-1) with hb | hb
    · have he : clip y' = -1 := by unfold clip; exact max_eq_left ((min_le_right _ _).trans hb)
      exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (by unfold speed; rw [he]; exact inv_anti₀ hu (by linarith)))
        (by linarith)
    rcases le_total y' 1 with hm | hm
    · rw [clip_eq (abs_le.mpr ⟨hb, hm⟩), sub_self, mul_zero]
    have he : clip y' = 1 := by simp [clip, min_eq_left hm]
    exact mul_nonneg (sub_nonneg.mpr (inv_anti₀ hv (by linarith))) (by linarith)
  unfold energy
  linarith [speed_cancel y]

lemma energy_zero : energy 0 0 = 0 := by
  simp [energy, clip_eq (by norm_num : |(0 : ℝ)| ≤ 1)]

lemma reading_zero : reading 0 0 = 0 := by
  simp [reading, bend, clip_eq (by norm_num : |(0 : ℝ)| ≤ 1)]

end LongTails.Proofs.SignedClock
