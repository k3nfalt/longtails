import LongTails.Proofs.PowerMarginEntropyCost
import LongTails.Proofs.PowerMarginVelocity
import LongTails.Proofs.PowerMarginTame

open Real Finset

namespace LongTails.Proofs.PowerMarginSchedule

open PowerMarginJet PowerMarginMoment PowerMarginFields PowerMarginCargoPath
  PowerMarginHash PowerMarginView

variable {d n l : ℕ} {D L τ : ℝ}

namespace Window

variable (W : Window D L d n l)
include W

open PowerMarginBackdrop

set_option maxRecDepth 3000 in
lemma safe (i : Fin (l+1)) :
    (band l i)^2/radius L/√d*(64*√(entropy (Space d) (8*l))*(2*speed (8*l) (band l i))^2)
      ≤ 1/(256*((l:ℝ)+1)) := by
  have hc := zero_lt_one.trans_le Cpos
  have hL := zero_lt_one.trans_le W.size
  have hd := W.hp
  have hh := band_pos l i
  have hr := zero_lt_one.trans_le W.radius_one
  have hv := speed_nonneg hh (8*l)
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_left W.root (by norm_num : (0:ℝ) ≤ 64))
    (pow_le_pow_left₀ (by positivity) (W.velocity hh) 2) (sq_nonneg _) (by positivity))
    (by positivity)) ?_
  unfold radius
  field_simp
  linarith only [W.finish,W.size]

lemma stable {B : Grid d} (hl : B.l = l) (hm : B.m = 8*l) (hr : B.R = radius L) :
    B.Stable (8*l) := by
  subst l
  refine ⟨W.hp,hm.symm ▸ W.mn,?_,?_,?_,W.tail⟩
  · have := W.hp
    rw [entropy_eq]
    exact Nat.succ_le_of_lt (by positivity)
  · intro i
    rw [hm]
    exact W.reach i
  · intro i
    rw [Grid.amp,hr,hm]
    exact W.safe i

end Window

end LongTails.Proofs.PowerMarginSchedule
