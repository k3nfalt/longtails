import LongTails.Proofs.SeparableLogisticThreeSampleHot

namespace LongTails.Proofs.SeparableLogisticClippedCore

noncomputable def size (c ε L : ℝ) := min c (min (1/ε) ((c/(ε*L))^(1/3:ℝ)))

lemma scale {c ε : ℝ} (cp : 0<c) (ep : 0<ε) (small : ε<1) :
    let L:=Real.log (1/ε)
    let X:=size c ε L
    0<L ∧ 0<X ∧ X≤c ∧ X≤1/ε ∧ X^3*(ε*L)≤c := by
  intro L X
  have lp : 0<L := Real.log_pos ((one_lt_div ep).mpr small)
  have pos : 0<c/(ε*L) := div_pos cp (mul_pos ep lp)
  let Y:=(c/(ε*L))^(1/3:ℝ)
  have yp : 0<Y := Real.rpow_pos_of_pos pos _
  have cube : Y^3=c/(ε*L) := by
    dsimp only [Y];rw [one_div];exact Real.rpow_inv_natCast_pow pos.le (by decide : (3:ℕ)≠0)
  have xp : 0<X := lt_min cp (lt_min (one_div_pos.mpr ep) yp)
  have ycap : X≤Y := (min_le_right ..).trans (min_le_right ..)
  have third := pow_le_pow_left₀ xp.le ycap 3
  rw [cube] at third
  exact ⟨lp,xp,min_le_left ..,(min_le_right ..).trans (min_le_left ..),(le_div_iff₀ (mul_pos ep lp)).mp third⟩

end LongTails.Proofs.SeparableLogisticClippedCore
