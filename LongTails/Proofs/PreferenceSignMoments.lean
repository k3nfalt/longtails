import LongTails.Proofs.RademacherDirections
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

namespace LongTails.Proofs.PreferenceSignMoments

open RademacherDirections

lemma cosh_sum_bound {d : ℕ} (a : Fin d → ℝ) (t : ℝ) :
    ∑ b, Real.cosh (t * lin a b) ≤ 2 ^ d * Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2) := by
  induction d with
  | zero => simp [lin]
  | succ d ih =>
    let a' : Fin d → ℝ := fun i => a i.succ
    rw [sum_cons]
    have hid (b : Fin d → Bool) :
        Real.cosh (t * lin a (Fin.cons true b)) + Real.cosh (t * lin a (Fin.cons false b)) =
        (2 * Real.cosh (t * a 0)) * Real.cosh (t * lin a' b) := by
      simp only [lin_succ, sgn, ite_true, Bool.false_eq_true, ite_false, mul_one, mul_neg_one]
      rw [show t * (a 0 + lin a' b) = t * lin a' b + t * a 0 by ring,
        show t * (-(a 0) + lin a' b) = t * lin a' b - t * a 0 by ring,
        Real.cosh_add, Real.cosh_sub]
      ring
    simp_rw [hid]
    rw [← Finset.mul_sum]
    calc
      _ ≤ (2 * Real.exp ((t * a 0) ^ 2 / 2)) *
          (2 ^ d * Real.exp (t ^ 2 * (∑ i, a' i ^ 2) / 2)) := by
          gcongr
          · exact Real.cosh_le_exp_half_sq _
          · exact ih a'
      _ = _ := by
        rw [Fin.sum_univ_succ, show t ^ 2 * (a 0 ^ 2 + ∑ i, a' i ^ 2) / 2 =
          (t * a 0) ^ 2 / 2 + t ^ 2 * (∑ i, a' i ^ 2) / 2 by ring, Real.exp_add]
        ring

lemma even_moment_bound {d : ℕ} (a : Fin d → ℝ) (q : ℕ) (t : ℝ) :
    t ^ (2 * q) * (∑ b, lin a b ^ (2 * q)) ≤
      (2 * q).factorial * (2 ^ d * Real.exp (t ^ 2 * (∑ i, a i ^ 2) / 2)) := by
  have h (x : ℝ) : x ^ (2 * q) ≤ (2 * q).factorial * Real.cosh x := by
    have hl := (Real.hasSum_cosh x).summable.le_tsum q (fun n _ =>
      div_nonneg (by rw [pow_mul]; positivity) (by positivity))
    rw [← Real.cosh_eq_tsum] at hl
    exact (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))).mp hl |>.trans_eq (mul_comm _ _)
  calc
    _ = ∑ b, (t * lin a b) ^ (2 * q) := by simp [Finset.mul_sum, mul_pow]
    _ ≤ ∑ b, (2 * q).factorial * Real.cosh (t * lin a b) := Finset.sum_le_sum fun b _ => h _
    _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact cosh_sum_bound a t

lemma ball_pair_moment {d : ℕ} (a : Fin d → ℝ) (ha : ∑ i, a i ^ 2 ≤ 4)
    (q : ℕ) (hq : 0 < q) :
    ∑ b, lin a b ^ (2*q) ≤ 2 ^ d * (24 * (q:ℝ)) ^ q := by
  let t := Real.sqrt ((q:ℝ)/2)
  have hq' : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have ht : t ^ 2 = (q:ℝ)/2 := Real.sq_sqrt (by positivity)
  have h := even_moment_bound a q t
  rw [pow_mul, ht] at h
  have he : Real.exp (((q:ℝ)/2) * (∑ i, a i ^ 2) / 2) ≤ 3 ^ q := by
    calc
      _ ≤ Real.exp (q:ℝ) := Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ha hq'.le])
      _ = (Real.exp 1)^q := by rw [← Real.exp_nat_mul]; simp
      _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
  have hfac : ((2*q).factorial : ℝ) ≤ (2*(q:ℝ)) ^ (2*q) := by
    exact_mod_cast Nat.factorial_le_pow (2*q)
  have hR : ((2*q).factorial : ℝ) * (2 ^ d * Real.exp (((q:ℝ)/2) * (∑ i, a i ^ 2) / 2)) ≤
      (2*(q:ℝ)) ^ (2*q) * (2 ^ d * 3 ^ q) := by gcongr
  have hnorm : (2*(q:ℝ)) ^ (2*q) * (2 ^ d * 3 ^ q) =
      ((q:ℝ)/2)^q * (2 ^ d * (24*(q:ℝ))^q) := by
    rw [pow_mul]
    calc
      _ = (2:ℝ)^d * (((2*(q:ℝ))^2 * 3)^q) := by rw [mul_pow ((2*(q:ℝ))^2) 3 q]; ring
      _ = (2:ℝ)^d * ((((q:ℝ)/2)*(24*(q:ℝ)))^q) := by ring_nf
      _ = _ := by rw [mul_pow ((q:ℝ)/2) (24*(q:ℝ)) q]; ring
  exact le_of_mul_le_mul_left
    ((h.trans hR).trans_eq hnorm) (pow_pos (by positivity : 0 < (q:ℝ)/2) q)

end LongTails.Proofs.PreferenceSignMoments
