import LongTails.Proofs.PowerMarginSpline

open Real Set

namespace LongTails.Proofs.PowerMarginLogit

open PowerMarginSpline

noncomputable def chance (y x : ℝ) := (1+y*clip x)/2

noncomputable def score (y x : ℝ) := y * speed x / (1+y*clip x)

noncomputable def change (y x : ℝ) := y * accel x / (1+y*clip x) - score y x ^ 2

variable {y : ℝ}

lemma cover (hy : |y| = 1) (x : ℝ) : 1/2 ≤ 1+y*clip x ∧ 1+y*clip x ≤ 3/2 := by
  have h : |y*clip x| ≤ 1/2 := by rw [abs_mul,hy,one_mul]; exact cap _
  constructor <;> linarith [(abs_le.mp h).1,(abs_le.mp h).2]

lemma den (hy : |y| = 1) (x : ℝ) : 0 < 1+y*clip x :=
  lt_of_lt_of_le (by norm_num) (cover hy _).1

lemma possible (hy : |y| = 1) (x : ℝ) : chance y x ∈ Icc (1/4:ℝ) (3/4) := by
  unfold chance
  obtain ⟨h₁,h₂⟩ := cover hy x
  constructor <;> linarith

lemma small (hy : |y| = 1) (x : ℝ) : |score y x| ≤ 2 := by
  rw [score,abs_div,abs_of_pos (den hy x),abs_mul,hy,one_mul,div_le_iff₀ (den hy x)]
  linarith [(fast x).1,(cover hy x).1]

lemma bias (hy : |y| = 1) (x : ℝ) : |score y x - y| ≤ 18*|x| := by
  have hh : score y x-y = y*((speed x-1) - y*clip x) / (1+y*clip x) := by
    rw [score]
    have := den hy x
    field_simp
    ring
  rw [hh,abs_div,abs_of_pos (den hy x),abs_mul,hy,one_mul,div_le_iff₀ (den hy x)]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,hy,one_mul]
  nlinarith only [(fast x).2.2,size x,
    mul_le_mul_of_nonneg_left (cover hy x).1 (abs_nonneg x)]

lemma change_bound (hy : |y| = 1) (x : ℝ) : |change y x| ≤ 20 := by
  refine (abs_sub _ _).trans ?_
  have ha : |y * accel x / (1+y*clip x)| ≤ 16 := by
    rw [abs_div,abs_of_pos (den hy x),abs_mul,hy,one_mul,div_le_iff₀ (den hy x)]
    linarith [(fast x).2.1,(cover hy x).1]
  rw [abs_pow]
  nlinarith only [ha,pow_le_pow_left₀ (abs_nonneg _) (small hy x) 2]

lemma prob_diff (hy : |y| = 1) (x : ℝ) :
    HasDerivAt (chance y) (score y x * chance y x) x := by
  unfold chance
  convert (((clip_deriv x).const_mul y).const_add 1).div_const 2 using 1
  unfold score
  have := den hy x
  field_simp

lemma score_diff (hy : |y| = 1) (x : ℝ) : HasDerivAt (score y) (change y x) x := by
  unfold score
  convert ((speed_deriv x).const_mul y).div (((clip_deriv x).const_mul y).const_add 1)
    (den hy x).ne' using 1
  unfold change score
  have := den hy x
  field_simp

lemma cont (hy : |y| = 1) : Continuous (change y) := by
  have hc := continuous_iff_continuousAt.mpr (fun x => (score_diff hy x).continuousAt)
  have ht := continuous_iff_continuousAt.mpr (fun x => (clip_deriv x).continuousAt)
  unfold change
  exact (continuous_const.mul PowerMarginSpline.cont |>.div
    (continuous_const.add (continuous_const.mul ht)) (fun x => (den hy x).ne')).sub (hc.pow 2)

end LongTails.Proofs.PowerMarginLogit
