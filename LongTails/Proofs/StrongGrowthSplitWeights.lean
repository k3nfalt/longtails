import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

namespace LongTails.Proofs.StrongGrowthSplitWeights

lemma weight_dichotomy {A a r Q L S P R J : ℝ}
    (hA : 0 < A) (hr : 0 < r) (hQ : 0 < Q) (hL : 0 ≤ L)
    (hS : 0 ≤ S) (hP : 0 ≤ P) (hR : 0 < R) (hJ : 1 ≤ J)
    (hbase : 8192 * Q * A * r^2 * L ≤ 1)
    (hscale : S * R * r ≤ J)
    (hid : a * (1 + 8192 * Q * A * r *
      (r * (L + 2*S*P) + P/R)) = A*r) :
    A*r/4 ≤ a ∨ R ≤ 49152 * Q * J * a * P := by
  let B := 8192 * Q * A * r * P * (2 * S * r + 1/R)
  let C := 8192 * Q * A * r^2 * L
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hid' : a * (1+C+B) = A*r := by dsimp [C,B]; linear_combination hid
  have ha : 0 < a := by
    by_contra! h
    have := mul_nonpos_of_nonpos_of_nonneg h (by linarith : 0 ≤ 1+C+B)
    nlinarith only [this, hid', mul_pos hA hr]
  by_cases hb : B ≤ 2
  · left
    have hc : C ≤ 1 := hbase
    nlinarith only [hid', mul_nonneg ha.le (by linarith : 0 ≤ 4-(1+C+B))]
  right
  have hc : C ≤ 1 := hbase
  have hbig : A*r ≤ 2 * a * B := by
    nlinarith only [hid', mul_nonneg ha.le (show 0 ≤ B-(1+C) by linarith)]
  have hcancel : 1 ≤ 16384 * Q * a * P * (2 * S * r + 1/R) := by
    apply (le_of_mul_le_mul_left (a := A*r) _ (mul_pos hA hr))
    dsimp [B] at hbig
    linarith only [show (A*r) * (16384*Q*a*P*(2*S*r+1/R)) =
      2*a*(8192*Q*A*r*P*(2*S*r+1/R)) by ring, hbig]
  have hR' := mul_le_mul_of_nonneg_right hcancel hR.le
  have hs : (2*S*r+1/R)*R ≤ 3*J := by
    rw [add_mul, one_div_mul_cancel hR.ne']
    linarith only [hJ, hscale, show 2*S*r*R = 2*(S*R*r) by ring]
  nlinarith only [hR', mul_le_mul_of_nonneg_left hs
    (show 0 ≤ 16384*Q*a*P by positivity)]

lemma incremental_progress {A a J B r : ℝ}
    (hA : 0 < A) (ha : 0 < a) (haA : a ≤ A) (hJ : 0 ≤ J) (hB : 0 ≤ B)
    (hid : r * (4*J+128*B*Real.sqrt A) = 1)
    (hfast : A*r ≤ 4*a) :
    1 ≤ 32*J*(Real.log (A+a)-Real.log A) +
      1536*B*(Real.sqrt (A+a)-Real.sqrt A) := by
  have hAa : 0 < A+a := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hA hAa)
  rw [Real.log_div hA.ne' hAa.ne'] at hlog
  have hlog' : a ≤ (A+a)*(Real.log (A+a)-Real.log A) := by
    have := mul_le_mul_of_nonneg_left hlog hAa.le
    field_simp [hAa.ne'] at this
    linarith
  have hlogpos := sub_nonneg.mpr (Real.log_le_log hA (by linarith : A ≤ A+a))
  have hl : a ≤ 2*A*(Real.log (A+a)-Real.log A) := hlog'.trans
    (mul_le_mul_of_nonneg_right (by linarith) hlogpos)
  have hs := Real.sq_sqrt hA.le
  have hs' := Real.sq_sqrt hAa.le
  have hs0 := Real.sqrt_nonneg A
  have hs0' := Real.sqrt_nonneg (A+a)
  have hd := sub_nonneg.mpr (Real.sqrt_le_sqrt (show A ≤ A+a by linarith))
  have hs2 : Real.sqrt (A+a) ≤ 2*Real.sqrt A := by nlinarith
  have ht : a ≤ 3*Real.sqrt A*(Real.sqrt (A+a)-Real.sqrt A) := by
    nlinarith only [hs, hs', mul_nonneg (sub_nonneg.mpr hs2) hd]
  have hm := mul_le_mul_of_nonneg_left ht hs0
  rw [show Real.sqrt A * (3 * Real.sqrt A * (Real.sqrt (A+a) - Real.sqrt A)) =
    3 * (Real.sqrt A)^2 * (Real.sqrt (A+a) - Real.sqrt A) by ring, hs] at hm
  have h := mul_le_mul_of_nonneg_right hfast
    (show 0 ≤ 4*J+128*B*Real.sqrt A by positivity)
  apply le_of_mul_le_mul_left (a := A) _ hA
  nlinarith only [h, congrArg (fun z : ℝ => A*z) hid,
    mul_le_mul_of_nonneg_left hl (show 0 ≤ 16*J by positivity),
    mul_le_mul_of_nonneg_left hm (show 0 ≤ 512*B by positivity)]

end LongTails.Proofs.StrongGrowthSplitWeights
