import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic

namespace LongTails.Proofs.BatchedOrderIndistinguishability

def slope (cap : ℕ) (high rare : Bool) : ℝ :=
  if rare then (if high then 8 else 2) * (cap : ℝ) else -1

lemma sum_slope (cap : ℕ) (high : Bool) (block : List Bool) :
    (block.map (slope cap high)).sum =
      ((if high then 8 else 2) * (cap : ℝ) + 1) * (block.count true : ℝ) - block.length := by
  induction block with
  | nil => simp
  | cons bit rest ih =>
    cases bit <;> simp [slope, ih] <;> ring

lemma sum_slope_pos {cap : ℕ} (hcap : 0 < cap) (high : Bool) {block : List Bool}
    (hlen : block.length ≤ cap) (hrare : 0 < block.count true) :
    0 < (block.map (slope cap high)).sum := by
  rw [sum_slope]
  have hc : 1 ≤ (block.count true : ℝ) := by exact_mod_cast hrare
  have hl : (block.length : ℝ) ≤ cap := by exact_mod_cast hlen
  have hb : 0 < (cap : ℝ) := by exact_mod_cast hcap
  cases high <;> dsimp <;> nlinarith [mul_nonneg hb.le (sub_nonneg.mpr hc)]

lemma sum_slope_compare {cap : ℕ} (hcap : 0 < cap) (block : List Bool)
    (hlen : block.length ≤ cap) (u v : ℝ) :
    (u * (block.map (slope cap false)).sum ≤ v * (block.map (slope cap false)).sum) ↔
      (u * (block.map (slope cap true)).sum ≤ v * (block.map (slope cap true)).sum) := by
  by_cases hr : 0 < block.count true
  · rw [mul_le_mul_iff_left₀ (sum_slope_pos hcap false hlen hr),
      mul_le_mul_iff_left₀ (sum_slope_pos hcap true hlen hr)]
  · have hz : block.count true = 0 := Nat.eq_zero_of_not_pos hr
    simp [sum_slope, hz]

noncomputable def meanSlope (cap : ℕ) (high : Bool) : ℝ :=
  (1 / (4 * (cap : ℝ))) * slope cap high true +
    (1 - 1 / (4 * (cap : ℝ))) * slope cap high false

lemma meanSlope_low {cap : ℕ} (hcap : 0 < cap) : meanSlope cap false ≤ -(1 / 4) := by
  have hb : 1 ≤ (cap : ℝ) := by exact_mod_cast hcap
  simp [meanSlope, slope]
  field_simp
  nlinarith

lemma meanSlope_high {cap : ℕ} (hcap : 0 < cap) : 1 ≤ meanSlope cap true := by
  have hb : 1 ≤ (cap : ℝ) := by exact_mod_cast hcap
  simp [meanSlope, slope]
  field_simp
  nlinarith

end LongTails.Proofs.BatchedOrderIndistinguishability
