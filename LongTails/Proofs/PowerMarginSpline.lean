import LongTails.Proofs.HsProfile
import LongTails.Proofs.PowerMarginMellin

open Real Set

namespace LongTails.Proofs.PowerMarginSpline

open HsProfile

noncomputable def difference (n : ℕ) (t : ℝ) :=
  cut (t-1/4)^n - 2*cut (t-3/8)^n + cut (t-1/2)^n

noncomputable def clip (t : ℝ) :=
  t - 32/3*difference 3 t + 32/3*difference 3 (-t)

noncomputable def speed (t : ℝ) :=
  1 - 32*difference 2 t - 32*difference 2 (-t)

noncomputable def accel (t : ℝ) :=
  -64*difference 1 t + 64*difference 1 (-t)

lemma diff (n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    HasDerivAt (difference n) (n*difference (n-1) t) t := by
  have h (a : ℝ) : HasDerivAt (fun x => cut (x-a)^n) (n*cut (t-a)^(n-1)) t := by
    simpa using! ((hasDerivAt_cut_pow n hn _).comp t ((hasDerivAt_id' t).sub_const a))
  unfold difference
  convert ((h (1/4)).sub ((h (3/8)).const_mul 2)).add (h (1/2)) using 1
  ring

lemma clip_deriv (t : ℝ) : HasDerivAt clip (speed t) t := by
  unfold clip speed
  convert ((hasDerivAt_id' t).sub ((diff 3 (by decide) t).const_mul (32/3))).add
    (((diff 3 (by decide) (-t)).comp t (hasDerivAt_id' t).neg).const_mul (32/3)) using 1
  · rfl
  norm_num
  ring

lemma speed_deriv (t : ℝ) : HasDerivAt speed (accel t) t := by
  unfold speed accel
  convert (((diff 2 (by decide) t).const_mul 32).const_sub 1).sub
    (((diff 2 (by decide) (-t)).comp t (hasDerivAt_id' t).neg).const_mul 32) using 1
  · rfl
  norm_num
  ring

lemma cont : Continuous accel := by
  unfold accel difference cut
  fun_prop

lemma idle {t : ℝ} (ht : t ≤ 1/4) {n : ℕ} (hn : 0 < n) : difference n t = 0 := by
  unfold difference
  rw [cut_of_nonpos (by linarith : t-1/4 ≤ 0),cut_of_nonpos (by linarith : t-3/8 ≤ 0),
    cut_of_nonpos (by linarith : t-1/2 ≤ 0)]
  simp [hn.ne']

lemma outside {t : ℝ} (ht : 1/2 ≤ t) : clip t = 3/8 := by
  unfold clip
  rw [idle (by linarith : -t ≤ 1/4) (by decide)]
  unfold difference
  rw [cut_of_nonneg (by linarith : 0 ≤ t-1/4),cut_of_nonneg (by linarith : 0 ≤ t-3/8),
    cut_of_nonneg (by linarith : 0 ≤ t-1/2)]
  ring

lemma bounds (t : ℝ) :
    0 ≤ 32*difference 2 t ∧ 32*difference 2 t ≤ 1 ∧ 0 ≤ 64*difference 1 t ∧
    64*difference 1 t ≤ 8 := by
  unfold difference cut
  rcases le_total t (1/4) with h|h
  · rw [max_eq_right (by linarith : t-1/4 ≤ 0),max_eq_right (by linarith : t-3/8 ≤ 0),
      max_eq_right (by linarith : t-1/2 ≤ 0)]
    norm_num
  rw [max_eq_left (by linarith : 0 ≤ t-1/4)]
  rcases le_total t (3/8) with h'|h'
  · rw [max_eq_right (by linarith : t-3/8 ≤ 0),max_eq_right (by linarith : t-1/2 ≤ 0)]
    constructor
    · nlinarith [sq_nonneg (t-1/4)]
    refine ⟨?_,?_,?_⟩ <;> nlinarith
  rw [max_eq_left (by linarith : 0 ≤ t-3/8)]
  rcases le_total t (1/2) with h''|h''
  · rw [max_eq_right (by linarith : t-1/2 ≤ 0)]
    refine ⟨?_,?_,?_,?_⟩ <;> nlinarith [sq_nonneg (t-1/2)]
  rw [max_eq_left (by linarith : 0 ≤ t-1/2)]
  refine ⟨?_,?_,?_,?_⟩ <;> linarith

lemma inside {t : ℝ} (ht : |t| ≤ 1/4) : clip t = t ∧ speed t = 1 := by
  have h₁ := (le_abs_self t).trans ht
  have h₂ := (neg_le_abs t).trans ht
  unfold clip speed
  rw [idle h₁ (by decide),idle h₂ (by decide),idle h₁ (by decide),idle h₂ (by decide)]
  simp

lemma fast (t : ℝ) : |speed t| ≤ 1 ∧ |accel t| ≤ 8 ∧ |speed t - 1| ≤ 8*|t| := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := bounds t
  obtain ⟨g₁,g₂,g₃,g₄⟩ := bounds (-t)
  refine ⟨?_,?_,?_⟩
  · rw [speed,abs_le]; constructor <;> linarith
  · rw [accel,abs_le]; constructor <;> linarith
  rcases le_total |t| (1/4) with h|h
  · rw [(inside h).2,sub_self,abs_zero]; positivity
  rw [speed,abs_le]; constructor <;> linarith

lemma size (t : ℝ) : |clip t| ≤ |t| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f:=clip) (f':=speed) (s:=univ) (C:=1)
    (fun x _ => (clip_deriv x).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using (fast x).1)
    convex_univ (mem_univ t) (mem_univ 0)
  have h₀ := (inside (t:=0) (by norm_num)).1
  simpa [h₀,Real.norm_eq_abs] using h

lemma cap (t : ℝ) : |clip t| ≤ 1/2 := by
  rcases le_total |t| (1/2) with h|h
  · exact (size t).trans h
  rcases le_abs.mp h with hp|hp
  · rw [outside hp]; norm_num
  have he : clip t = -clip (-t) := by unfold clip; rw [neg_neg]; ring
  rw [he,outside hp]; norm_num

end LongTails.Proofs.PowerMarginSpline
