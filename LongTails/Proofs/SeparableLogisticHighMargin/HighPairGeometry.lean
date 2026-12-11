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

lemma active_read {B δ z:ℝ} (bp:0<B) (_dp:0<δ) (small:δ≤1/1000)
    (cold:exp (-(B*(δ/1000)))<δ/500)
    (act:sigmoid (-(B*z))∈Icc (δ/500) (δ/2)):z∈Icc 0 (δ/1000):=by
  constructor
  · by_contra! n
    have e:=Real.sigmoid_monotone (show 0≤ -(B*z) by nlinarith only [mul_nonpos_of_nonneg_of_nonpos bp.le n.le])
    rw [sigmoid_zero] at e;linarith only [e,act.2,small]
  · by_contra! n
    have e:=Replay.binary (y:=(0:ℝ)) bp.le (Or.inl ⟨rfl,n.le⟩)
    linarith only [(abs_le.mp e).2,act.1,cold]
lemma straddle {f:Frame} {w:State} (k:f.k=129/100) (θ:f.θ=3/4) (d:f.δ∈Ioc (0:ℝ) (1/10^6))
    (Z:tilt f w∈Icc (2*f.δ/100) (16*f.δ/100)) (h:10*f.δ≤w.h)
    (mark:(w.first∈Icc 0 (f.δ/1000)) ∨ (w.second f∈Icc 0 (f.δ/1000))):
    ((w.first∈Icc 0 (f.δ/1000) → w.second f∈Icc (f.δ/50) (4*f.δ/10)) ∧
     (w.second f∈Icc 0 (f.δ/1000) → w.first∈Icc (f.δ/50) (4*f.δ/10))) ∧ f.δ≤w.third f:=by
  have a : f.a ∈ Icc (99/100:ℝ) 1 := by dsimp [Frame.a]; constructor <;> linarith only [d.1,d.2]
  have ranges := companion_scores f w (s:=f.δ/1000) (low:=f.δ/50) (high:=4*f.δ/10)
    rfl (by linarith only [Z.1,d.1]) (by norm_num) a (by linarith only [d.1])
    (by linarith only [d.1]) (by linarith only [d.1,Z.1]) (by linarith only [d.1,Z.2])
  have half (close : w.first∈Icc 0 (f.δ/1000)) :=
    ranges.1 ((abs_of_nonneg close.1).trans_le close.2)
  have other (close : w.second f∈Icc 0 (f.δ/1000)) :=
    ranges.2 ((abs_of_nonneg close.1).trans_le close.2)
  have caps : w.first ≤ 4*f.δ/10 ∧ w.second f ≤ 4*f.δ/10 := by
    rcases mark with close | close
    · exact ⟨by linarith only [close.2,d.1],(half close).2⟩
    · exact ⟨(other close).2,by linarith only [close.2,d.1]⟩
  have lower := third_from_caps f w (by rw [θ,k]; norm_num) (by rw [k]; norm_num) caps.1 caps.2
  rw [θ,k] at lower
  exact ⟨⟨half,other⟩,by linarith only [h,lower,d.1]⟩

end LogisticUniformCollision.HighPulse
