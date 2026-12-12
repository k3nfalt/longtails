import LongTails.Proofs.SeparableLogisticHighMargin.HighWarmAngles
namespace LogisticUniformCollision.HighPulse
open Replay HighWarm Real Set
lemma pair_tilt (f:Frame) (w:State):w.first+f.a*w.second f=(1+f.a)*tilt f w:=by dsimp only [State.first,State.second,tilt,Frame.a];ring
lemma companion_scores (f : Frame) (w : State) {Z s low high a₀ : ℝ}
    (hz : tilt f w = Z) (nz : 0 ≤ Z) (pos : 0 < a₀) (ha : f.a ∈ Icc a₀ 1)
    (nl : 0 ≤ low) (nh : 0 ≤ high) (lo : low+s ≤ (1+a₀)*Z)
    (hi : 2*Z+s ≤ a₀*high) :
    (|w.first| ≤ s → w.second f ∈ Icc low high) ∧
    (|w.second f| ≤ s → w.first ∈ Icc low high) := by
  have weights := pair_tilt f w
  rw [hz] at weights
  have bounds {r q x y : ℝ} (r0 : 0 ≤ r) (r1 : r ≤ 1) (q0 : a₀ ≤ q) (q1 : q ≤ 1)
      (small : |x| ≤ s) (eq : r*x + q*y = (1+f.a)*Z) : y ∈ Icc low high := by
    have err : |r*x| ≤ s := by
      rw [abs_mul, abs_of_nonneg r0]
      exact (mul_le_of_le_one_left (abs_nonneg x) r1).trans small
    constructor
    · by_contra! hyn
      have hy := (mul_lt_mul_of_pos_left hyn (pos.trans_le q0)).trans_le (mul_le_of_le_one_left nl q1)
      nlinarith only [eq, (abs_le.mp err).2, lo, mul_le_mul_of_nonneg_right ha.1 nz, hy]
    · by_contra! hyn
      have hy := (mul_le_mul_of_nonneg_right q0 nh).trans_lt (mul_lt_mul_of_pos_left hyn (pos.trans_le q0))
      nlinarith only [eq, (abs_le.mp err).1, hi, mul_le_mul_of_nonneg_right ha.2 nz, hy]
  constructor <;> intro close
  · exact bounds zero_le_one le_rfl ha.1 ha.2 close (by simpa only [one_mul] using weights)
  · exact bounds (pos.le.trans ha.1) ha.2 (ha.1.trans ha.2) le_rfl close (by simpa only [one_mul,add_comm] using weights)

end LogisticUniformCollision.HighPulse
