import LongTails.Proofs.GradedEnvelopeConvergence
import LongTails.Proofs.DampedAccelerated

namespace LongTails.Proofs.GradedEnvelope

open OracleTemplate LongTails.Algorithms.GradedEnvelope

lemma tuning {L R ε α : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hα : 0 < α) (hsmall : α ≤ 1 / 16) :
    let T := L * R ^ 2 / ε
    let d := ⌈Real.log (2 + T) / (2 * Real.log (1 / (32 * α ^ 2)))⌉₊
    let b := Real.exp (Real.log (2 + T) / (2 * d))
    0 < d ∧ 1 ≤ b ∧ α ^ 2 ≤ radiusSq b ∧ scale L b d * R ^ 2 ≤ ε := by
  intro T d b
  have hT : 0 ≤ T := by unfold T; positivity
  have hlog := Real.log_pos (show 1 < 2 + T by linarith)
  have hc : 1 < 1 / (32 * α ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith
  have hp := Real.log_pos hc
  have hd : 0 < d := Nat.ceil_pos.mpr (by positivity)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : 1 ≤ b := Real.one_le_exp (by positivity)
  have he : b ≤ 1 / (32 * α ^ 2) := by
    have hh : Real.log (2 + T) / (2 * Real.log (1 / (32 * α ^ 2))) ≤ (d : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)] at hh
    unfold b
    rw [← Real.exp_log (show 0 < 1 / (32 * α ^ 2) by positivity), Real.exp_le_exp,
      div_le_iff₀ (by positivity)]
    linarith
  have hid : (b ^ 2) ^ d = 2 + T := by
    unfold b
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    rw [show (d : ℝ) * ((↑(2 : ℕ) : ℝ) * (Real.log (2 + T) / (2 * d))) =
      Real.log (2 + T) by push_cast; field_simp, Real.exp_log (by positivity)]
  refine ⟨hd, hb, ?_, ?_⟩
  · have hb0 : 0 < b := by linarith
    rw [le_div_iff₀ (by positivity)] at he
    unfold radiusSq
    rw [le_div_iff₀ (by positivity)]
    linarith
  · rw [scale, hid, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hh : T * ε = L * R ^ 2 := div_mul_cancel₀ _ hε.ne'
    linarith

lemma factor_cost {T : ℝ} (hT : 0 ≤ T) {d : ℕ} (hd : 0 < d) :
    let b := Real.exp (Real.log (2 + T) / (2 * d))
    2 * (b * (46 + 15 * Real.log b)) ^ d =
      2 * Real.sqrt (2 + T) * (46 + 15 * (Real.log (2 + T) / (2 * d))) ^ d := by
  intro b
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hb : b ^ d = Real.sqrt (2 + T) := by
    apply (sq_eq_sq₀ (by unfold b; positivity) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    unfold b
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul,
      show (↑(2 : ℕ) : ℝ) * (d * (Real.log (2 + T) / (2 * d))) =
        Real.log (2 + T) by push_cast; field_simp, Real.exp_log (by positivity)]
  rw [mul_pow, hb, ← mul_assoc, show Real.log b = _ from Real.log_exp _]

lemma old_cost (L R ε α : ℝ) :
    let A := L * R ^ 2 / ε / (1 - α)
    7 * Real.sqrt (L * R ^ 2 / ((1 - α) * ε)) +
      11 * α ^ 2 * L * R ^ 2 / ((1 - α) * ε) = 7 * Real.sqrt A + 11 * α ^ 2 * A := by
  intro A
  have he : L * R ^ 2 / ((1 - α) * ε) = A := by unfold A; simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [he]
  unfold A
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

end LongTails.Proofs.GradedEnvelope
